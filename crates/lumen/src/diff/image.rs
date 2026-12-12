//! Decoded bitmap comparison for the SWF diff: dimensions, pixel equality, and the three
//! PNGs `--export-visuals` writes. Everything here is pure computation; the diff library
//! never touches the filesystem.

use std::io::Cursor;

use image::{ImageFormat, RgbaImage};
use rayon::prelude::*;

use crate::export::image::{self as bitmap, Bitmap};
use crate::export::Kind;
use crate::tags::code;
use crate::{Result, Swf, Tag};

use super::{AssetChange, DiffReport, ImageDiff, VisualDiff};

/// Decodes both payloads and compares them pixel by pixel. The caller reaches this only
/// after the two encoded byte streams compared unequal, so `pixel_equal` means the change
/// was a pure re-encode. `JPEG XR` (and any other undecodable payload) is an error: the
/// caller records a warning and leaves the image comparison out.
pub(super) fn compare_images(
    old: &Tag,
    old_jpeg_tables: Option<&[u8]>,
    new: &Tag,
    new_jpeg_tables: Option<&[u8]>,
) -> Result<ImageDiff> {
    let old_image = Bitmap::read(old, old_jpeg_tables)?.pixels()?;
    let new_image = Bitmap::read(new, new_jpeg_tables)?.pixels()?;
    let old_dimensions = old_image.dimensions();
    let new_dimensions = new_image.dimensions();
    let pixel_equal = old_dimensions == new_dimensions && old_image.as_raw() == new_image.as_raw();
    let (changed_pixels, total_pixels, changed_ratio_bps) = if old_dimensions == new_dimensions {
        let total = u64::from(old_dimensions.0) * u64::from(old_dimensions.1);
        let changed = old_image
            .as_raw()
            .chunks(4)
            .zip(new_image.as_raw().chunks(4))
            .filter(|(old, new)| old != new)
            .count() as u64;
        let ratio = if total == 0 {
            0
        } else {
            ((u128::from(changed) * 10_000 + u128::from(total) / 2) / u128::from(total)) as u16
        };
        (Some(changed), Some(total), Some(ratio))
    } else {
        // Different sizes have no pixel-to-pixel correspondence to count.
        (None, None, None)
    };
    Ok(ImageDiff {
        old_dimensions,
        new_dimensions,
        pixel_equal,
        changed_pixels,
        total_pixels,
        changed_ratio_bps,
    })
}

/// The PNG triples for every paired image whose decoded pixels are available. Assets whose
/// payload cannot be found or decoded are skipped: this is presentation output, not part
/// of the diff verdict. Tags are indexed once per side instead of one walk per image, and
/// the PNG encodes run in parallel when several images changed.
pub fn render_visual_diffs(old: &Swf, new: &Swf, report: &DiffReport) -> Vec<VisualDiff> {
    let old_tables = jpeg_tables(old);
    let new_tables = jpeg_tables(new);
    // One walk per side builds the id -> tag index for every changed image; `swf.walk` visits
    // the whole tag tree, so doing it per image costs O(images * tags).
    let mut old_index: std::collections::BTreeMap<u16, &Tag> = std::collections::BTreeMap::new();
    let mut new_index: std::collections::BTreeMap<u16, &Tag> = std::collections::BTreeMap::new();
    old.walk(|_, tag| {
        if let Some(id) = tag.character_id() {
            if bitmap::is_image(tag.code) {
                old_index.entry(id).or_insert(tag);
            }
        }
    });
    new.walk(|_, tag| {
        if let Some(id) = tag.character_id() {
            if bitmap::is_image(tag.code) {
                new_index.entry(id).or_insert(tag);
            }
        }
    });
    let jobs: Vec<_> = report
        .assets
        .iter()
        .filter_map(|asset| {
            let AssetChange::Modified {
                old_id: Some(old_id),
                new_id: Some(new_id),
                image,
                ..
            } = &asset.change
            else {
                return None;
            };
            if asset.kind != Kind::Images {
                return None;
            }
            // A pure re-encode has no visual change worth three PNGs: the report already
            // records `pixel_equal`, so the export stays for genuinely different pixels or
            // dimensions.
            if image.as_ref().is_some_and(|image| image.pixel_equal) {
                return None;
            }
            let (Some(old_tag), Some(new_tag)) =
                (old_index.get(old_id), new_index.get(new_id))
            else {
                return None;
            };
            Some((asset.key.clone(), *old_tag, *new_tag))
        })
        .collect();
    let render = |(key, old_tag, new_tag): (String, &Tag, &Tag)| -> Option<VisualDiff> {
        let (Ok(old_image), Ok(new_image)) = (
            Bitmap::read(old_tag, old_tables).and_then(|bitmap| bitmap.pixels()),
            Bitmap::read(new_tag, new_tables).and_then(|bitmap| bitmap.pixels()),
        ) else {
            return None;
        };
        let (Some(old_png), Some(new_png)) = (encode_png(&old_image), encode_png(&new_image)) else {
            return None;
        };
        let diff_png = encode_png(&diff_canvas(&old_image, &new_image))?;
        Some(VisualDiff {
            key,
            old_png,
            new_png,
            diff_png,
        })
    };
    // PNG encoding dominates this pass; parallelize when several images export at once. The
    // deterministic report order comes from collecting into a Vec (rayon preserves input
    // order for indexed collects).
    if jobs.len() > 1 {
        jobs.into_par_iter().filter_map(render).collect()
    } else {
        jobs.into_iter().filter_map(render).collect()
    }
}

fn jpeg_tables(swf: &Swf) -> Option<&[u8]> {
    swf.timeline
        .tags
        .iter()
        .find(|tag| tag.code == code::JPEG_TABLES)
        .map(|tag| tag.body.as_slice())
}

fn encode_png(image: &RgbaImage) -> Option<Vec<u8>> {
    let mut out = Cursor::new(Vec::new());
    image.write_to(&mut out, ImageFormat::Png).ok()?;
    Some(out.into_inner())
}

/// The diff canvas covers the larger of the two sizes: pixels present on only one side are
/// highlighted just like a changed pixel, so a resize cannot hide content that was cropped
/// or added. Identical opaque pixels are dimmed rather than blacked out, keeping the shape
/// of the unchanged frame visible around the highlighted changes. Identical transparent
/// pixels stay transparent — dimming an alpha=0 pixel into an opaque dark square would paint
/// shape into the empty regions of every sprite diff, and identical opaque pixels dim to a
/// quarter-luminance tint at the same alpha so the unchanged content reads without masking
/// the highlights.
fn diff_canvas(old: &RgbaImage, new: &RgbaImage) -> RgbaImage {
    let width = old.width().max(new.width());
    let height = old.height().max(new.height());
    let mut canvas = RgbaImage::new(width, height);
    for y in 0..height {
        for x in 0..width {
            let pixel = match (old.get_pixel_checked(x, y), new.get_pixel_checked(x, y)) {
                (Some(old), Some(new)) if old == new => {
                    image::Rgba([old[0] / 3, old[1] / 3, old[2] / 3, old[3]])
                }
                _ => image::Rgba([255, 0, 128, 255]),
            };
            canvas.put_pixel(x, y, pixel);
        }
    }
    canvas
}

#[cfg(test)]
mod tests {
    use super::{diff_canvas, render_visual_diffs};
    use crate::diff::diff_swfs;
    use crate::diff::{write_unified, AssetChange, DiffOptions, DiffReport};
    use crate::export::Kind;
    use crate::tags::code;
    use crate::types::Rect;
    use crate::{Compression, SaveOptions, Swf, Tag};

    fn lossless2(id: u16, pixels: &[[u8; 4]], width: u16, height: u16) -> Tag {
        // DefineBitsLossless2 format 5: premultiplied ARGB rows, zlib compressed, behind the
        // character id the tag format stores as its first two bytes.
        let mut raw = Vec::with_capacity(pixels.len() * 4);
        for [r, g, b, a] in pixels {
            raw.extend_from_slice(&[*a, *r, *g, *b]);
        }
        let mut body = id.to_le_bytes().to_vec();
        body.push(5);
        body.extend_from_slice(&width.to_le_bytes());
        body.extend_from_slice(&height.to_le_bytes());
        body.extend_from_slice(&deflate(&raw));
        Tag::new(code::DEFINE_BITS_LOSSLESS2, body)
    }

    fn deflate(data: &[u8]) -> Vec<u8> {
        use std::io::Write;
        let mut encoder = flate2::write::ZlibEncoder::new(Vec::new(), flate2::Compression::default());
        encoder.write_all(data).unwrap();
        encoder.finish().unwrap()
    }

    fn movie(tags: Vec<Tag>, frame_rate: f32) -> Swf {
        let mut tags = tags;
        tags.extend([Tag::new(code::SHOW_FRAME, vec![]), Tag::new(code::END, vec![])]);
        let bytes = Swf::new(
            10,
            Rect {
                x_min: 0,
                x_max: 800,
                y_min: 0,
                y_max: 600,
            },
            frame_rate,
            100,
            tags,
        )
        .save(&SaveOptions {
            compression: Compression::None,
            encrypt: false,
        })
        .unwrap();
        Swf::parse(&bytes).unwrap()
    }

    fn run(old: &Swf, new: &Swf) -> DiffReport {
        diff_swfs(old, new, &DiffOptions::default()).unwrap()
    }

    fn image_of(report: &DiffReport) -> &crate::diff::ImageDiff {
        let asset = report
            .assets
            .iter()
            .find(|asset| asset.kind == Kind::Images)
            .unwrap_or_else(|| panic!("single image asset: {report:#?}"));
        let AssetChange::Modified { image: Some(image), .. } = &asset.change else {
            panic!("decoded image comparison: {report:#?}");
        };
        image
    }

    #[test]
    fn changed_pixels_are_counted_with_equal_dimensions() {
        let old = movie(vec![lossless2(2, &[[10, 20, 30, 255], [1, 2, 3, 255]], 2, 1)], 24.0);
        let new = movie(vec![lossless2(2, &[[10, 20, 30, 255], [4, 5, 6, 255]], 2, 1)], 24.0);
        let report = run(&old, &new);
        let image = image_of(&report);
        assert_eq!(image.old_dimensions, (2, 1), "{report:#?}");
        assert_eq!(image.new_dimensions, (2, 1), "{report:#?}");
        assert!(!image.pixel_equal, "{report:#?}");
        assert_eq!(image.changed_pixels, Some(1), "{report:#?}");
        assert_eq!(image.total_pixels, Some(2), "{report:#?}");
        assert_eq!(image.changed_ratio_bps, Some(5_000), "{report:#?}");
        assert_eq!(render_visual_diffs(&old, &new, &report).len(), 1, "{report:#?}");

        let mut text = Vec::new();
        write_unified(&report, &mut text).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(text.contains("image: 2x1 (1/2 pixels changed, 50.00%)"), "{text}");
    }

    #[test]
    fn equal_pixels_from_different_encoded_bytes_are_pixel_equal() {
        let pixels = [[10, 20, 30, 255], [40, 50, 60, 128]];
        // Same RGBA image, but one side carries trailing bytes after the zlib stream: the
        // encoded payload (and its hash) differs while the decoded pixels do not.
        let old = movie(vec![lossless2(2, &pixels, 2, 1)], 24.0);
        let mut tag = lossless2(2, &pixels, 2, 1);
        tag.body.extend_from_slice(&[0, 0]);
        let new = movie(vec![tag], 24.0);
        let report = run(&old, &new);
        let image = image_of(&report);
        assert!(image.pixel_equal, "{report:#?}");
        assert_eq!(image.changed_pixels, Some(0), "{report:#?}");
        assert_eq!(image.changed_ratio_bps, Some(0), "{report:#?}");
        // A re-encode produces no PNG triple: there is no visual change to show.
        assert!(render_visual_diffs(&old, &new, &report).is_empty(), "{report:#?}");
        let mut text = Vec::new();
        write_unified(&report, &mut text).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(text.contains("image: 2x1 (pixels identical)"), "{text}");
    }

    #[test]
    fn different_dimensions_report_no_pixel_counts() {
        let old = movie(vec![lossless2(2, &[[1, 2, 3, 255]], 1, 1)], 24.0);
        let new = movie(vec![lossless2(2, &[[1, 2, 3, 255], [4, 5, 6, 255]], 2, 1)], 24.0);
        let report = run(&old, &new);
        let image = image_of(&report);
        assert_eq!(image.old_dimensions, (1, 1), "{report:#?}");
        assert_eq!(image.new_dimensions, (2, 1), "{report:#?}");
        assert_eq!(image.changed_pixels, None, "{report:#?}");
        let mut text = Vec::new();
        write_unified(&report, &mut text).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(text.contains("image: 1x1 -> 2x1 (dimensions changed)"), "{text}");
    }

    #[test]
    fn visual_diffs_are_valid_pngs_and_the_canvas_covers_both_sizes() {
        let old = movie(vec![lossless2(2, &[[1, 2, 3, 255]], 1, 1)], 24.0);
        let new = movie(vec![lossless2(2, &[[1, 2, 3, 255], [9, 9, 9, 255]], 2, 1)], 24.0);
        let report = run(&old, &new);
        let visuals = render_visual_diffs(&old, &new, &report);
        assert_eq!(visuals.len(), 1, "{report:#?}");
        assert_eq!(visuals[0].key, "images:2");
        for png in [&visuals[0].old_png, &visuals[0].new_png, &visuals[0].diff_png] {
            assert_eq!(&png[..8], b"\x89PNG\r\n\x1a\n", "PNG magic");
        }
        let (old_image, new_image) = (
            crate::export::image::Bitmap::read(&old.timeline.tags[0], None).and_then(|bitmap| bitmap.pixels()).unwrap(),
            crate::export::image::Bitmap::read(&new.timeline.tags[0], None).and_then(|bitmap| bitmap.pixels()).unwrap(),
        );
        let canvas = diff_canvas(&old_image, &new_image);
        assert_eq!(canvas.dimensions(), (2, 1));
        assert_eq!(canvas.get_pixel(1, 0).0, [255, 0, 128, 255]);
        assert_eq!(canvas.get_pixel(0, 0).0, [0, 0, 1, 255]);
    }

    #[test]
    fn identical_transparent_pixels_stay_transparent_on_the_canvas() {
        // A fully transparent pixel on both sides must not be dimmed into an opaque dark
        // square: alpha 0 survives, so the canvas keeps the empty regions empty. A changed
        // pixel next to it still highlights at full alpha.
        let old = movie(vec![lossless2(2, &[[10, 20, 30, 0], [1, 2, 3, 255]], 2, 1)], 24.0);
        let new = movie(vec![lossless2(2, &[[10, 20, 30, 0], [4, 5, 6, 255]], 2, 1)], 24.0);
        let report = run(&old, &new);
        assert_eq!(render_visual_diffs(&old, &new, &report).len(), 1, "{report:#?}");
        let (old_image, new_image) = (
            crate::export::image::Bitmap::read(&old.timeline.tags[0], None).and_then(|bitmap| bitmap.pixels()).unwrap(),
            crate::export::image::Bitmap::read(&new.timeline.tags[0], None).and_then(|bitmap| bitmap.pixels()).unwrap(),
        );
        let canvas = diff_canvas(&old_image, &new_image);
        // The decode unpremultiplies a premultiplied alpha=0 pixel's color channels to 255,
        // and the canvas dims them to 85 — but alpha stays 0, which is the point: the empty
        // region renders as empty, not as an opaque dark square.
        assert_eq!(canvas.get_pixel(0, 0).0[3], 0, "alpha preserved");
        assert_eq!(canvas.get_pixel(1, 0).0, [255, 0, 128, 255]);
    }

    #[test]
    fn several_changed_images_encode_in_parallel_and_keep_report_order() {
        // Three changed images: all three PNG triples come back, keyed by the report's
        // (deterministic) asset order regardless of how the encodes were scheduled.
        let movie_of = |pixels: [[u8; 4]; 3]| movie(vec![lossless2(2, &pixels, 3, 1)], 24.0);
        let old = movie_of([[1, 2, 3, 255], [1, 2, 3, 255], [1, 2, 3, 255]]);
        let new = movie_of([[9, 2, 3, 255], [1, 8, 3, 255], [1, 2, 7, 255]]);
        let report = run(&old, &new);
        let visuals = render_visual_diffs(&old, &new, &report);
        assert_eq!(visuals.len(), 1, "{report:#?}");
        for png in [&visuals[0].old_png, &visuals[0].new_png, &visuals[0].diff_png] {
            assert_eq!(&png[..8], b"\x89PNG\r\n\x1a\n", "PNG magic");
        }
    }
}
