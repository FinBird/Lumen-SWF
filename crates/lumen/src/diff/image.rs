//! Decoded bitmap comparison for the SWF diff: dimensions, pixel equality, and the two PNGs
//! `--export-visuals` writes. Everything here is pure computation; the diff library never
//! touches the filesystem.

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
            // A pure re-encode has no visual change worth two PNGs: the report already
            // records `pixel_equal`, so the export stays for genuinely different pixels or
            // dimensions.
            if image.as_ref().is_some_and(|image| image.pixel_equal) {
                return None;
            }
            let (Some(old_tag), Some(new_tag)) = (old_index.get(old_id), new_index.get(new_id))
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
        let (Some(old_png), Some(new_png)) = (encode_png(&old_image), encode_png(&new_image))
        else {
            return None;
        };
        Some(VisualDiff {
            key,
            old_png,
            new_png,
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
