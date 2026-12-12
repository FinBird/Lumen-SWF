//! Human-readable fields for each tag, for the details panel and `lumen-swf-cli info`.

use serde::Serialize;

use crate::error::{Error, Result};
use crate::io::Reader;
use crate::tags::{code::*, Tag};
use crate::types::{Rect, Rgba};

#[derive(Debug, Clone, Serialize)]
pub struct Field {
    pub name: String,
    pub value: String,
}

struct Out(Vec<Field>);

impl Out {
    fn f(&mut self, name: &str, value: impl ToString) {
        self.0.push(Field { name: name.into(), value: value.to_string() });
    }

    fn rect(&mut self, name: &str, r: Rect) {
        self.f(
            name,
            format!("{} × {} px at ({}, {})", r.width_px(), r.height_px(), r.x_min as f64 / 20.0, r.y_min as f64 / 20.0),
        );
    }

    fn flags(&mut self, name: &str, value: u32, names: &[(u32, &str)]) {
        let set: Vec<&str> = names.iter().filter(|(m, _)| value & m != 0).map(|(_, n)| *n).collect();
        self.f(name, if set.is_empty() { "none".to_string() } else { set.join(", ") });
    }
}

pub fn describe(tag: &Tag) -> Vec<Field> {
    let mut out = Out(Vec::new());
    out.f("Tag", format!("{} ({})", tag.name(), tag.code));
    out.f("Offset", format!("0x{:x}", tag.offset));
    out.f("Length", format!("{} bytes{}", tag.body.len(), if tag.long_header { ", long header" } else { "" }));
    if let Some(e) = &tag.error {
        out.f("Error", e);
    }
    let mut r = Reader::new(&tag.body);
    if let Err(e) = fields(tag, &mut r, &mut out) {
        out.f("Parse error", e);
    }
    if let Some(data) = crate::action::scripts::place_object_amf(tag, 10) {
        match crate::amf::read_amf3(data) {
            Ok((amf, v)) => out.f("AMF data", crate::amf::to_text(&amf, &v)),
            Err(e) => out.f("AMF data", format!("unreadable: {e}")),
        }
    }
    out.0
}

fn image_kind(data: &[u8]) -> &'static str {
    let data = data.strip_prefix(&[0xff, 0xd9, 0xff, 0xd8]).unwrap_or(data);
    if data.starts_with(&[0x89, b'P', b'N', b'G']) {
        "PNG"
    } else if data.starts_with(b"GIF8") {
        "GIF"
    } else if data.starts_with(&[0xff, 0xd8]) {
        "JPEG"
    } else {
        "unknown"
    }
}

pub fn sound_format(f: u32) -> &'static str {
    match f {
        0 => "Uncompressed (native endian)",
        1 => "ADPCM",
        2 => "MP3",
        3 => "Uncompressed (little endian)",
        4 => "Nellymoser 16 kHz",
        5 => "Nellymoser 8 kHz",
        6 => "Nellymoser",
        11 => "Speex",
        _ => "unknown",
    }
}

const SOUND_RATES: [u32; 4] = [5512, 11025, 22050, 44100];

fn id_name_list(r: &mut Reader, out: &mut Out, label: &str) -> Result<()> {
    let entries = meta::id_name_list(r)?;
    out.f("Count", entries.len());
    for entry in entries {
        out.f(label, format!("{}: {}", entry.id, entry.name));
    }
    Ok(())
}

fn fields(tag: &Tag, r: &mut Reader, out: &mut Out) -> Result<()> {
    match tag.code {
        SET_BACKGROUND_COLOR => out.f("Color", meta::background_color(r)?.hex()),
        FILE_ATTRIBUTES => {
            let v = meta::file_attributes(r)?;
            out.flags(
                "Flags",
                v,
                &[
                    (0x40, "UseDirectBlit"),
                    (0x20, "UseGPU"),
                    (0x10, "HasMetadata"),
                    (0x08, "ActionScript3"),
                    (0x04, "NoCrossDomainCache"),
                    (0x02, "SwfRelativeUrls"),
                    (0x01, "UseNetwork"),
                ],
            );
        }
        FRAME_LABEL => {
            out.f("Name", r.string()?);
            if !r.is_empty() {
                out.f("Named anchor", r.u8()? != 0);
            }
        }
        EXPORT_ASSETS => id_name_list(r, out, "Export")?,
        SYMBOL_CLASS => id_name_list(r, out, "Symbol")?,
        IMPORT_ASSETS | IMPORT_ASSETS2 => {
            let (url, entries) = meta::import_assets(r, tag.code)?;
            out.f("URL", url);
            out.f("Count", entries.len());
            for entry in entries {
                out.f("Import", format!("{}: {}", entry.id, entry.name));
            }
        }
        METADATA => out.f("XML", meta::metadata(r)?),
        SCRIPT_LIMITS => {
            let (max_recursion, timeout) = meta::script_limits(r)?;
            out.f("Max recursion depth", max_recursion);
            out.f("Script timeout (s)", timeout);
        }
        PRODUCT_INFO => {
            let (product, edition, major, minor, build, date) = meta::product_info(r)?;
            out.f("Product ID", product);
            out.f("Edition", edition);
            out.f("Version", format!("{major}.{minor}"));
            out.f("Build", build);
            out.f("Compile date (ms since epoch)", date);
        }
        PROTECT | ENABLE_DEBUGGER => {
            if let Some(hash) = meta::protect_hash(r)? {
                out.f("Password hash", hash);
            }
        }
        ENABLE_DEBUGGER2 => {
            if let Some(hash) = meta::debugger2_hash(r)? {
                out.f("Password hash", hash);
            }
        }
        DEBUG_ID => out.f("UUID", meta::debug_id(r.rest())),
        DEFINE_BINARY_DATA => {
            out.f("Character ID", r.u16()?);
            r.skip(4)?;
            out.f("Data", format!("{} bytes", r.remaining()));
        }
        DO_ABC => out.f("ABC", format!("{} bytes", r.remaining())),
        DO_ABC2 => {
            out.flags("Flags", r.u32()?, &[(1, "LazyInitialize")]);
            out.f("Name", r.string()?);
            out.f("ABC", format!("{} bytes", r.remaining()));
        }
        DO_ACTION => out.f("Actions", format!("{} bytes", r.remaining())),
        DO_INIT_ACTION => {
            out.f("Sprite ID", r.u16()?);
            out.f("Actions", format!("{} bytes", r.remaining()));
        }
        DEFINE_SPRITE => {
            out.f("Character ID", r.u16()?);
            out.f("Frame count", r.u16()?);
            if let Some(s) = &tag.sprite {
                out.f("Child tags", s.tags.len());
            }
        }
        DEFINE_BITS => {
            out.f("Character ID", r.u16()?);
            out.f("Format", "JPEG (uses JPEGTables)");
        }
        DEFINE_BITS_JPEG2 => {
            out.f("Character ID", r.u16()?);
            out.f("Format", image_kind(r.rest()));
        }
        DEFINE_BITS_JPEG3 | DEFINE_BITS_JPEG4 => {
            out.f("Character ID", r.u16()?);
            let alpha_offset = r.u32()? as usize;
            if tag.code == DEFINE_BITS_JPEG4 {
                out.f("Deblocking", r.fixed8()?);
            }
            let rest = r.rest();
            out.f("Format", image_kind(rest));
            out.f("Image data", format!("{alpha_offset} bytes"));
            out.f("Alpha data (zlib)", format!("{} bytes", rest.len().saturating_sub(alpha_offset)));
        }
        DEFINE_BITS_LOSSLESS | DEFINE_BITS_LOSSLESS2 => {
            out.f("Character ID", r.u16()?);
            let fmt = r.u8()?;
            out.f(
                "Format",
                match fmt {
                    3 => "8-bit colormapped",
                    4 => "15-bit RGB",
                    5 if tag.code == DEFINE_BITS_LOSSLESS => "24-bit RGB",
                    5 => "32-bit ARGB",
                    _ => "unknown",
                },
            );
            out.f("Size", format!("{} × {}", r.u16()?, r.u16()?));
            if fmt == 3 {
                out.f("Colors", r.u8()? as u32 + 1);
            }
        }
        JPEG_TABLES => out.f("Tables", format!("{} bytes", r.remaining())),
        DEFINE_SOUND => {
            out.f("Character ID", r.u16()?);
            let fmt = r.ub(4)?;
            out.f("Format", sound_format(fmt));
            out.f("Rate", format!("{} Hz", SOUND_RATES[r.ub(2)? as usize]));
            out.f("Sample size", if r.bit()? { "16-bit" } else { "8-bit" });
            out.f("Channels", if r.bit()? { "stereo" } else { "mono" });
            out.f("Sample count", r.u32()?);
        }
        SOUND_STREAM_HEAD | SOUND_STREAM_HEAD2 => {
            r.ub(4)?;
            out.f("Playback rate", format!("{} Hz", SOUND_RATES[r.ub(2)? as usize]));
            out.f("Playback size", if r.bit()? { "16-bit" } else { "8-bit" });
            out.f("Playback channels", if r.bit()? { "stereo" } else { "mono" });
            let fmt = r.ub(4)?;
            out.f("Stream format", sound_format(fmt));
            out.f("Stream rate", format!("{} Hz", SOUND_RATES[r.ub(2)? as usize]));
            out.f("Stream size", if r.bit()? { "16-bit" } else { "8-bit" });
            out.f("Stream channels", if r.bit()? { "stereo" } else { "mono" });
            out.f("Samples per block", r.u16()?);
            if fmt == 2 && r.remaining() >= 2 {
                out.f("Latency seek", r.i16()?);
            }
        }
        SOUND_STREAM_BLOCK => out.f("Data", format!("{} bytes", r.remaining())),
        START_SOUND => out.f("Sound ID", r.u16()?),
        START_SOUND2 => out.f("Sound class", r.string()?),
        DEFINE_SHAPE | DEFINE_SHAPE2 | DEFINE_SHAPE3 | DEFINE_SHAPE4 => {
            out.f("Character ID", r.u16()?);
            out.rect("Bounds", Rect::read(r)?);
            if tag.code == DEFINE_SHAPE4 {
                out.rect("Edge bounds", Rect::read(r)?);
                out.flags("Flags", r.u8()? as u32, &[(4, "UsesFillWindingRule"), (2, "UsesNonScalingStrokes"), (1, "UsesScalingStrokes")]);
            }
        }
        DEFINE_MORPH_SHAPE | DEFINE_MORPH_SHAPE2 => {
            out.f("Character ID", r.u16()?);
            out.rect("Start bounds", Rect::read(r)?);
            out.rect("End bounds", Rect::read(r)?);
        }
        DEFINE_TEXT | DEFINE_TEXT2 => {
            out.f("Character ID", r.u16()?);
            out.rect("Bounds", Rect::read(r)?);
        }
        DEFINE_EDIT_TEXT => edit_text(r, out)?,
        DEFINE_FONT => {
            out.f("Character ID", r.u16()?);
            let first = r.u16()?;
            out.f("Glyphs", first / 2);
        }
        DEFINE_FONT2 | DEFINE_FONT3 => {
            out.f("Character ID", r.u16()?);
            let flags = r.u8()?;
            out.flags(
                "Flags",
                flags as u32,
                &[(0x80, "HasLayout"), (0x40, "ShiftJIS"), (0x20, "SmallText"), (0x10, "ANSI"), (0x08, "WideOffsets"), (0x04, "WideCodes"), (0x02, "Italic"), (0x01, "Bold")],
            );
            out.f("Language", r.u8()?);
            let n = r.u8()? as usize;
            out.f("Name", String::from_utf8_lossy(r.bytes(n)?).trim_end_matches('\0'));
            out.f("Glyphs", r.u16()?);
        }
        DEFINE_FONT4 => {
            out.f("Character ID", r.u16()?);
            out.flags("Flags", r.u8()? as u32, &[(4, "HasFontData"), (2, "Italic"), (1, "Bold")]);
            out.f("Name", r.string()?);
        }
        DEFINE_FONT_NAME => {
            out.f("Font ID", r.u16()?);
            out.f("Name", r.string()?);
            out.f("Copyright", r.string()?);
        }
        DEFINE_FONT_INFO | DEFINE_FONT_INFO2 => {
            out.f("Font ID", r.u16()?);
            let n = r.u8()? as usize;
            out.f("Name", String::from_utf8_lossy(r.bytes(n)?));
        }
        DEFINE_FONT_ALIGN_ZONES => out.f("Font ID", r.u16()?),
        CSM_SETTINGS => {
            out.f("Text ID", r.u16()?);
            let flags = r.u8()?;
            out.f("Renderer", if flags & 0x40 != 0 { "Advanced" } else { "Normal" });
            out.f("Grid fit", ["None", "Pixel", "Subpixel", "?"][((flags >> 3) & 3) as usize]);
            out.f("Thickness", r.f32()?);
            out.f("Sharpness", r.f32()?);
        }
        DEFINE_SCALING_GRID => {
            out.f("Character ID", r.u16()?);
            out.rect("Splitter", Rect::read(r)?);
        }
        DEFINE_BUTTON => out.f("Character ID", r.u16()?),
        DEFINE_BUTTON2 => {
            out.f("Character ID", r.u16()?);
            out.f("Track as menu", r.u8()? & 1 != 0);
        }
        DEFINE_BUTTON_SOUND | DEFINE_BUTTON_CXFORM => out.f("Button ID", r.u16()?),
        DEFINE_VIDEO_STREAM => {
            out.f("Character ID", r.u16()?);
            out.f("Frames", r.u16()?);
            out.f("Size", format!("{} × {}", r.u16()?, r.u16()?));
            let flags = r.u8()?;
            out.f("Smoothing", flags & 1 != 0);
            out.f(
                "Codec",
                match r.u8()? {
                    2 => "Sorenson H.263",
                    3 => "Screen video",
                    4 => "VP6",
                    5 => "VP6 with alpha",
                    6 => "Screen video v2",
                    _ => "unknown",
                },
            );
        }
        VIDEO_FRAME => {
            out.f("Stream ID", r.u16()?);
            out.f("Frame", r.u16()?);
        }
        PLACE_OBJECT => {
            out.f("Character ID", r.u16()?);
            out.f("Depth", r.u16()?);
        }
        PLACE_OBJECT2 | PLACE_OBJECT3 | PLACE_OBJECT4 => place_object(tag.code, r, out)?,
        REMOVE_OBJECT => {
            out.f("Character ID", r.u16()?);
            out.f("Depth", r.u16()?);
        }
        REMOVE_OBJECT2 => out.f("Depth", r.u16()?),
        NAME_CHARACTER => {
            out.f("Character ID", r.u16()?);
            out.f("Name", r.string()?);
        }
        SET_TAB_INDEX => {
            out.f("Depth", r.u16()?);
            out.f("Tab index", r.u16()?);
        }
        DEFINE_SCENE_AND_FRAME_LABEL_DATA => {
            let (scenes, labels) = meta::scene_and_frame_labels(r)?;
            for (off, name) in scenes {
                out.f("Scene", format!("frame {}: {}", off + 1, name));
            }
            for (frame, name) in labels {
                out.f("Frame label", format!("frame {}: {}", frame + 1, name));
            }
        }
        ENABLE_TELEMETRY => {
            out.f("Password protected", meta::telemetry_digest(r)?.is_some());
        }
        GFX_EXPORTER_INFO => out.f("Exporter version", format!("0x{:x}", r.u16()?)),
        GFX_DEFINE_EXTERNAL_IMAGE | GFX_DEFINE_EXTERNAL_IMAGE2 | GFX_DEFINE_SUB_IMAGE | GFX_DEFINE_EXTERNAL_SOUND
        | GFX_DEFINE_EXTERNAL_STREAM_SOUND | GFX_DEFINE_COMPACTED_FONT => out.f("Character ID", r.u16()?),
        _ => {}
    }
    Ok(())
}

fn edit_text(r: &mut Reader, out: &mut Out) -> Result<()> {
    out.f("Character ID", r.u16()?);
    out.rect("Bounds", Rect::read(r)?);
    let f1 = r.u8()?;
    let f2 = r.u8()?;
    out.flags(
        "Flags",
        ((f1 as u32) << 8) | f2 as u32,
        &[
            (0x4000, "WordWrap"),
            (0x2000, "Multiline"),
            (0x1000, "Password"),
            (0x0800, "ReadOnly"),
            (0x0040, "AutoSize"),
            (0x0010, "NoSelect"),
            (0x0008, "Border"),
            (0x0004, "WasStatic"),
            (0x0002, "HTML"),
            (0x0001, "UseOutlines"),
        ],
    );
    let has_font = f1 & 0x01 != 0;
    if has_font {
        out.f("Font ID", r.u16()?);
    }
    if f2 & 0x80 != 0 {
        out.f("Font class", r.string()?);
    }
    if has_font {
        out.f("Font height", r.u16()? as f64 / 20.0);
    }
    if f1 & 0x04 != 0 {
        out.f("Text color", Rgba::read_rgba(r)?.hex());
    }
    if f1 & 0x02 != 0 {
        out.f("Max length", r.u16()?);
    }
    if f2 & 0x20 != 0 {
        out.f("Align", ["left", "right", "center", "justify"].get(r.u8()? as usize).copied().unwrap_or("?"));
        r.skip(8)?;
    }
    out.f("Variable", r.string()?);
    if f1 & 0x80 != 0 {
        out.f("Initial text", r.string()?);
    }
    Ok(())
}

fn place_object(code: u16, r: &mut Reader, out: &mut Out) -> Result<()> {
    let f1 = r.u8()?;
    let f2 = if code != PLACE_OBJECT2 { r.u8()? } else { 0 };
    out.f("Depth", r.u16()?);
    out.f("Mode", if f1 & 0x01 != 0 { if f1 & 0x02 != 0 { "replace" } else { "modify" } } else { "place" });
    if f2 & 0x08 != 0 || (f2 & 0x10 != 0 && f1 & 0x02 != 0) {
        out.f("Class name", r.string()?);
    }
    if f1 & 0x02 != 0 {
        out.f("Character ID", r.u16()?);
    }
    if f1 & 0x04 != 0 {
        let m = crate::types::Matrix::read(r)?;
        out.f("Matrix", format!("scaleX {} scaleY {} rotateSkew0 {} rotateSkew1 {} translateX {} translateY {} (twips)", m.a, m.d, m.b, m.c, m.tx, m.ty));
    }
    if f1 & 0x08 != 0 {
        let c = crate::types::ColorTransform::read(r, true)?;
        let [rm, gm, bm, am] = c.mult;
        let [ra, ga, ba, aa] = c.add;
        out.f("Color transform", format!("redMultTerm {rm} greenMultTerm {gm} blueMultTerm {bm} alphaMultTerm {am} redAddTerm {ra} greenAddTerm {ga} blueAddTerm {ba} alphaAddTerm {aa}"));
    }
    if f1 & 0x10 != 0 {
        out.f("Ratio", r.u16()?);
    }
    if f1 & 0x20 != 0 {
        out.f("Instance name", r.string()?);
    }
    if f1 & 0x40 != 0 {
        out.f("Clip depth", r.u16()?);
    }
    if f2 & 0x01 != 0 {
        out.f("Filters", r.u8()?);
        return Ok(());
    }
    if f2 & 0x02 != 0 {
        out.f("Blend mode", r.u8()?);
    }
    if f1 & 0x80 != 0 {
        out.f("Clip actions", "yes");
    }
    Ok(())
}

/// Names attached to characters by SymbolClass and ExportAssets.
pub fn character_names(swf: &crate::Swf) -> std::collections::HashMap<u16, String> {
    let mut names = std::collections::HashMap::new();
    for t in &swf.timeline.tags {
        if t.code == SYMBOL_CLASS || t.code == EXPORT_ASSETS {
            let mut r = Reader::new(&t.body);
            let Ok(n) = r.u16() else { continue };
            for _ in 0..n {
                let (Ok(id), Ok(name)) = (r.u16(), r.string()) else { break };
                names.entry(id).or_insert(name);
            }
        }
    }
    names
}

/// Byte-exact structured reads of the SWF-level control/metadata tags that both the info
/// renderer and the SWF differ need. Only the field layout lives here: each caller keeps its
/// own presentation (display names vs diff keys), so the tag grammar cannot drift apart
/// between the two views.
pub(crate) mod meta {
    use super::*;

    /// `FILE_ATTRIBUTES` flags word.
    pub fn file_attributes(r: &mut Reader) -> Result<u32> {
        r.u32()
    }

    /// `SCRIPT_LIMITS`: max recursion depth and timeout in seconds.
    pub fn script_limits(r: &mut Reader) -> Result<(u16, u16)> {
        Ok((r.u16()?, r.u16()?))
    }

    /// `METADATA`: the raw XML string. Line endings stay as stored; folding CRLF to LF is a
    /// presentation choice of the differ.
    pub fn metadata(r: &mut Reader) -> Result<String> {
        r.string()
    }

    /// `SET_BACKGROUND_COLOR` as RGB.
    pub fn background_color(r: &mut Reader) -> Result<Rgba> {
        Rgba::read_rgb(r)
    }

    /// `PROTECT` / `ENABLE_DEBUGGER`: optional password hash.
    pub fn protect_hash(r: &mut Reader) -> Result<Option<String>> {
        Ok(if r.is_empty() { None } else { Some(r.string()?) })
    }

    /// `ENABLE_DEBUGGER2`: two reserved bytes, then the optional password hash.
    pub fn debugger2_hash(r: &mut Reader) -> Result<Option<String>> {
        r.skip(2)?;
        protect_hash(r)
    }

    /// `ENABLE_TELEMETRY`: two reserved bytes, then an optional 32-byte digest.
    /// `Some(hex)` when the full digest is present, `None` when the tag only enables it.
    /// A shorter tail is an `Err`, so callers can report truncation rather than a shortened digest.
    pub fn telemetry_digest(r: &mut Reader) -> Result<Option<String>> {
        r.skip(2)?;
        match r.remaining() {
            0 => Ok(None),
            n if n >= 32 => Ok(Some(hex(r.rest()))),
            _ => Err(Error::Eof),
        }
    }

    /// `PRODUCT_INFO`: product id, edition, `(major, minor)` version, build number, and
    /// compile stamp, both 64-bit values read as low word first.
    pub fn product_info(r: &mut Reader) -> Result<(u32, u32, u8, u8, u64, u64)> {
        let product_id = r.u32()?;
        let edition = r.u32()?;
        let major = r.u8()?;
        let minor = r.u8()?;
        let build = u64::from(r.u32()?) | (u64::from(r.u32()?) << 32);
        let date = u64::from(r.u32()?) | (u64::from(r.u32()?) << 32);
        Ok((product_id, edition, major, minor, build, date))
    }

    /// `DEBUG_ID`: the whole body as hex.
    pub fn debug_id(body: &[u8]) -> String {
        hex(body)
    }

    /// One `id: name` entry of an id/name list tag.
    pub struct IdName {
        pub id: u16,
        pub name: String,
    }

    /// The `(count, entries)` of `EXPORT_ASSETS` / `SYMBOL_CLASS`.
    pub fn id_name_list(r: &mut Reader) -> Result<Vec<IdName>> {
        let count = r.u16()?;
        let mut entries = Vec::with_capacity(count as usize);
        for _ in 0..count {
            let id = r.u16()?;
            let name = r.string()?;
            entries.push(IdName { id, name });
        }
        Ok(entries)
    }

    /// `IMPORT_ASSETS` / `IMPORT_ASSETS2`: the source URL plus its id/name entries.
    pub fn import_assets(r: &mut Reader, tag_code: u16) -> Result<(String, Vec<IdName>)> {
        let url = r.string()?;
        if tag_code == IMPORT_ASSETS2 {
            r.skip(2)?;
        }
        Ok((url, id_name_list(r)?))
    }

    /// One named scene or frame label: its zero-based offset or frame number, plus the name.
    pub type SceneLabel = (u32, String);

    /// `DEFINE_SCENE_AND_FRAME_LABEL_DATA`: zero-based scene offsets and frame numbers with
    /// their names. Display code adds one; that stays the caller's choice.
    pub fn scene_and_frame_labels(r: &mut Reader) -> Result<(Vec<SceneLabel>, Vec<SceneLabel>)> {
        let scene_count = r.encoded_u32()?;
        let mut scenes = Vec::new();
        for _ in 0..scene_count {
            let offset = r.encoded_u32()?;
            let name = r.string()?;
            scenes.push((offset, name));
        }
        let label_count = r.encoded_u32()?;
        let mut labels = Vec::new();
        for _ in 0..label_count {
            let frame = r.encoded_u32()?;
            let name = r.string()?;
            labels.push((frame, name));
        }
        Ok((scenes, labels))
    }

    /// Lowercase hex, two characters per byte, shared by every digest this module emits.
    pub fn hex(bytes: &[u8]) -> String {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        let mut out = String::with_capacity(bytes.len() * 2);
        for &byte in bytes {
            out.push(HEX[(byte >> 4) as usize] as char);
            out.push(HEX[(byte & 0x0f) as usize] as char);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `EXPORT_ASSETS` / `SYMBOL_CLASS` body: count, then (id, null-terminated name)*.
    fn id_name_body(entries: &[(u16, &str)]) -> Vec<u8> {
        let mut body = (entries.len() as u16).to_le_bytes().to_vec();
        for (id, name) in entries {
            body.extend(id.to_le_bytes());
            body.extend_from_slice(name.as_bytes());
            body.push(0);
        }
        body
    }

    fn value<'a>(fields: &'a [Field], name: &str) -> &'a str {
        fields
            .iter()
            .find(|field| field.name == name)
            .map_or_else(|| panic!("missing {name}: {fields:?}"), |field| field.value.as_str())
    }

    fn position(fields: &[Field], name: &str) -> usize {
        fields
            .iter()
            .position(|field| field.name == name)
            .unwrap_or_else(|| panic!("missing {name}: {fields:?}"))
    }

    #[test]
    fn id_name_lists_report_their_count_before_the_entries() {
        for (code, label) in [(EXPORT_ASSETS, "Export"), (SYMBOL_CLASS, "Symbol")] {
            let fields = describe(&Tag::new(code, id_name_body(&[(3, "alpha"), (9, "beta")])));
            assert_eq!(value(&fields, "Count"), "2", "{fields:?}");
            // The count line precedes the entries, matching the pre-refactor output.
            let count = position(&fields, "Count");
            let first = position(&fields, label);
            assert!(count < first, "Count must precede {label}: {fields:?}");
            let entries: Vec<&str> = fields
                .iter()
                .filter(|field| field.name == label)
                .map(|field| field.value.as_str())
                .collect();
            assert_eq!(entries, ["3: alpha", "9: beta"], "{fields:?}");
        }
    }

    #[test]
    fn import_assets_report_url_then_count_then_entries() {
        let mut body = b"lib.swf\0".to_vec();
        body.extend(id_name_body(&[(5, "sym"), (8, "other")]));
        let fields = describe(&Tag::new(IMPORT_ASSETS, body));
        assert_eq!(value(&fields, "URL"), "lib.swf", "{fields:?}");
        assert_eq!(value(&fields, "Count"), "2", "{fields:?}");
        let url = position(&fields, "URL");
        let count = position(&fields, "Count");
        let first = position(&fields, "Import");
        assert!(url < count && count < first, "{fields:?}");
        let imports: Vec<&str> = fields
            .iter()
            .filter(|field| field.name == "Import")
            .map(|field| field.value.as_str())
            .collect();
        assert_eq!(imports, ["5: sym", "8: other"], "{fields:?}");

        // IMPORT_ASSETS2 carries two reserved bytes between the URL and the count.
        let mut body2 = b"lib2.swf\0".to_vec();
        body2.extend([0, 1]);
        body2.extend(id_name_body(&[(6, "only")]));
        let fields2 = describe(&Tag::new(IMPORT_ASSETS2, body2));
        assert_eq!(value(&fields2, "URL"), "lib2.swf", "{fields2:?}");
        assert_eq!(value(&fields2, "Count"), "1", "{fields2:?}");
        assert_eq!(value(&fields2, "Import"), "6: only", "{fields2:?}");
    }
}
