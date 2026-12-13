//! Asset export: images, sounds, binary data, fonts, texts, video streams, and rendered
//! shapes, morph shapes, frames, sprites and buttons.

pub mod batch;
pub mod flv;
pub mod font;
pub mod image;
pub mod inspection;
mod nellymoser;
pub mod sound;
pub mod swc;
pub mod text;
pub mod ttf;
pub mod video;

use std::cell::Cell;
use std::ops::ControlFlow;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use serde::Serialize;

use crate::abc::decomp::ctx::Ctx;
use crate::abc::decomp::item::It;
use crate::abc::decomp::script::{Pack, PackAst};
use crate::error::{Error, Result};
use crate::names::{make_file_name, Names};
use crate::render::display::{BUTTON_DOWN, BUTTON_HIT, BUTTON_OVER, BUTTON_UP};
use crate::render::{raster, Renderer};
use crate::tags::{code::*, Tag, Timeline};
use crate::Swf;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Kind {
    Images,
    Sounds,
    BinaryData,
    Fonts,
    Texts,
    Movies,
    Shapes,
    MorphShapes,
    Frames,
    Sprites,
    Buttons,
    Scripts,
}

impl Kind {
    pub const ALL: [Kind; 12] = [
        Kind::Images,
        Kind::Sounds,
        Kind::BinaryData,
        Kind::Fonts,
        Kind::Texts,
        Kind::Movies,
        Kind::Shapes,
        Kind::MorphShapes,
        Kind::Frames,
        Kind::Sprites,
        Kind::Buttons,
        Kind::Scripts,
    ];

    /// Folder name in the export layout.
    pub fn dir(self) -> &'static str {
        match self {
            Kind::Images => "images",
            Kind::Sounds => "sounds",
            Kind::BinaryData => "binaryData",
            Kind::Fonts => "fonts",
            Kind::Texts => "texts",
            Kind::Movies => "movies",
            Kind::Shapes => "shapes",
            Kind::MorphShapes => "morphshapes",
            Kind::Frames => "frames",
            Kind::Sprites => "sprites",
            Kind::Buttons => "buttons",
            Kind::Scripts => "scripts",
        }
    }

    pub fn parse(s: &str) -> Option<Kind> {
        let s = s.to_ascii_lowercase();
        Kind::ALL.into_iter().find(|k| k.dir().eq_ignore_ascii_case(&s) || k.dir().trim_end_matches('s').eq_ignore_ascii_case(&s)).or(match s.as_str() {
            "binary" => Some(Kind::BinaryData),
            "video" => Some(Kind::Movies),
            "morph" | "morphshape" => Some(Kind::MorphShapes),
            _ => None,
        })
    }

    pub fn of(code: u16) -> Option<Kind> {
        Some(match code {
            c if image::is_image(c) => Kind::Images,
            DEFINE_SOUND | SOUND_STREAM_HEAD | SOUND_STREAM_HEAD2 => Kind::Sounds,
            DEFINE_BINARY_DATA => Kind::BinaryData,
            c if font::is_font(c) => Kind::Fonts,
            c if text::is_text(c) => Kind::Texts,
            DEFINE_VIDEO_STREAM => Kind::Movies,
            c if crate::shape::is_shape(c) => Kind::Shapes,
            c if crate::morph::is_morph(c) => Kind::MorphShapes,
            DEFINE_SPRITE => Kind::Sprites,
            DEFINE_BUTTON | DEFINE_BUTTON2 => Kind::Buttons,
            DO_ABC | DO_ABC2 => Kind::Scripts,
            _ => return None,
        })
    }
}

#[derive(Debug, Clone, Copy, Default)]
pub struct Options {
    /// Write every image as PNG instead of keeping JPEG/GIF data as-is.
    pub png_only: bool,
    /// Decode every sound to WAV instead of keeping MP3 and wrapping other codecs in FLV.
    pub wav_only: bool,
    /// Shapes and morph shapes as PNG (default SVG; morph shapes then as start/end images).
    pub shapes_png: bool,
    /// Frames, sprites and buttons as SVG (default PNG).
    pub frames_svg: bool,
    /// Texts as SVG drawings instead of plain text.
    pub texts_svg: bool,
    /// Raster scale; 0 means 1.
    pub zoom: f32,
    /// AS3 scripts as p-code instead of decompiled ActionScript.
    pub scripts_pcode: bool,
}

impl Options {
    fn zoom(&self) -> f32 {
        if self.zoom > 0.0 { self.zoom } else { 1.0 }
    }
}

pub struct File {
    /// File name, possibly under a sub-folder (`DefineSprite_3/1.png`).
    pub name: String,
    pub mime: &'static str,
    pub data: Vec<u8>,
}

/// A browser-friendly rendition of an asset for the preview pane.
#[derive(Serialize)]
pub struct Preview {
    /// `image`, `audio`, `font`, `text` or `vector` (SVG).
    pub kind: &'static str,
    pub mime: &'static str,
    #[serde(skip)]
    pub data: Vec<u8>,
    pub text: Option<String>,
    /// A second rendition of `text`, such as p-code next to decompiled ActionScript.
    pub alt_text: Option<String>,
    pub note: Option<String>,
    /// Frames the preview can step through (sprites, buttons, the root timeline).
    pub frames: usize,
    pub frame: usize,
    pub frame_rate: f32,
}

const NL: &str = if cfg!(windows) { "\r\n" } else { "\n" };

/// The AST of one exported script, as its decompiler finalized it.
///
/// A visitor gets this synchronously, while the converted bodies are still on the working
/// stack; it must treat the borrowed views as read-only and cannot keep them past the call.
pub enum ScriptAst<'a> {
    /// AS3: a script pack's converted bodies, borrowed from the pack's printing state.
    As3 { ctx: &'a Ctx<'a>, pack: &'a Pack, ast: PackAst<'a> },
    /// AS1/2: the top-level statements after the printer's label dry run.
    As2(&'a [It]),
}

/// One script's AST visitor result together with its `.as` path relative to the scripts folder.
pub struct AstVisit<R> {
    pub path: String,
    pub value: R,
}

/// Shared lookups for exporting from one SWF.
pub struct Exporter<'a> {
    swf: &'a Swf,
    names: Names,
    jpeg_tables: Option<&'a [u8]>,
    renderer: Renderer<'a>,
    as3: OnceLock<As3>,
    /// AS1/2 field detection, cached lazily for each deobfuscation mode.
    as2_fields: [OnceLock<crate::action::decomp::uninit::Uninitialized>; 2],
    /// Automatic deobfuscation of every script this exporter decompiles, AS1/2 and AS3 alike.
    deobfuscate: Cell<bool>,
}

/// The SWF's parsed ABCs with their type index, built on first use.
struct As3 {
    abcs: Vec<(Vec<usize>, crate::abc::Abc)>,
    /// Built once, on first AS3 decompilation; the batch pre-fills `abcs` and leaves the
    /// index to the exporting worker.
    index: OnceLock<Arc<crate::abc::decomp::index::AbcIndex>>,
    swf: crate::abc::decomp::SwfContext,
}

/// Walks every DoABC tag of the SWF as (tag path, parsed ABC); unparsable ABCs are skipped.
pub(crate) fn parse_abc_tags(swf: &Swf) -> Vec<(Vec<usize>, crate::abc::Abc)> {
    parse_abc_tags_counted(swf).0
}

/// [`parse_abc_tags`] with the decode's attempt count: every tag that reached `Abc::parse`
/// (the lenient `tag_abc` gate, payload failure included) counts one. The single walk serves
/// both the parsed tags and the count.
pub(crate) fn parse_abc_tags_counted(swf: &Swf) -> (Vec<(Vec<usize>, crate::abc::Abc)>, usize) {
    let mut abcs = Vec::new();
    let mut attempts = 0usize;
    swf.walk(|path, t| {
        if let Some((data, _)) = crate::abc::tag_abc(t) {
            attempts += 1;
            if let Ok(abc) = crate::abc::Abc::parse(data) {
                abcs.push((path.to_vec(), abc));
            }
        }
    });
    (abcs, attempts)
}

const BUTTON_FRAMES: [(u8, &str); 4] = [(BUTTON_UP, "1_up"), (BUTTON_OVER, "2_over"), (BUTTON_DOWN, "3_down"), (BUTTON_HIT, "4_hittest")];

impl<'a> Exporter<'a> {
    pub fn new(swf: &'a Swf) -> Exporter<'a> {
        Self::with_deobfuscate(swf, false)
    }

    /// `new` with automatic deobfuscation turned on: the settings a UI preference or CLI flag
    /// hands to every script this exporter decompiles.
    pub fn with_deobfuscate(swf: &'a Swf, deobfuscate: bool) -> Exporter<'a> {
        let jpeg_tables = swf.timeline.tags.iter().find(|t| t.code == JPEG_TABLES).map(|t| &t.body[..]);
        Exporter { swf, names: Names::new(swf), jpeg_tables, renderer: Renderer::new(swf), as3: OnceLock::new(), as2_fields: Default::default(), deobfuscate: Cell::new(deobfuscate) }
    }

    pub fn swf(&self) -> &'a Swf {
        self.swf
    }

    /// Whether this exporter decompiles with automatic deobfuscation.
    pub fn deobfuscate(&self) -> bool {
        self.deobfuscate.get()
    }

    /// Updates the deobfuscation setting of an existing exporter (a UI preference toggle).
    pub fn set_deobfuscate(&self, on: bool) {
        self.deobfuscate.set(on);
    }

    /// The decompiler settings this exporter decompiles with.
    fn cfg(&self) -> crate::abc::decomp::ctx::Config {
        crate::abc::decomp::ctx::Config { deobfuscate: self.deobfuscate.get(), ..Default::default() }
    }

    fn as3(&self) -> &As3 {
        self.as3.get_or_init(|| As3 { abcs: parse_abc_tags(self.swf), index: OnceLock::new(), swf: crate::abc::decomp::SwfContext::of(self.swf) })
    }

    /// The SWF's type index, built once from the parsed ABCs on the first AS3 lookup.
    fn as3_index(&self) -> &Arc<crate::abc::decomp::index::AbcIndex> {
        self.as3().index.get_or_init(|| crate::abc::decomp::index_for(&self.as3().abcs.iter().map(|(_, a)| a).collect::<Vec<_>>()))
    }

    /// Builds an exporter over a SWF whose ABC tags were parsed earlier (the batch prescan),
    /// so the export phase decodes nothing twice. The type index is still built lazily here,
    /// so `abcs` must not change after this call.
    pub(crate) fn with_parsed(swf: &'a Swf, abcs: Vec<(Vec<usize>, crate::abc::Abc)>, deobfuscate: bool) -> Exporter<'a> {
        let e = Self::with_deobfuscate(swf, deobfuscate);
        e.as3.set(As3 { abcs, index: OnceLock::new(), swf: crate::abc::decomp::SwfContext::of(swf) }).ok();
        e
    }

    fn abc_at(&self, path: &[usize]) -> Result<&crate::abc::Abc> {
        self.as3().abcs.iter().find(|(p, _)| p == path).map(|(_, a)| a).ok_or_else(|| Error::Other("not an ABC tag".into()))
    }

    /// Whether an ABC of the SWF defines the class (raw dotted name).
    pub fn has_as3_class(&self, class: &str) -> bool {
        self.as3().abcs.iter().any(|(_, abc)| crate::abc::decomp::find_class(abc, class).is_some())
    }

    /// Whether the class (raw dotted name) extends `base`, following superclasses in the SWF.
    pub fn as3_extends(&self, class: &str, base: &str) -> bool {
        let mut name = class.to_string();
        for _ in 0..64 {
            let mut next = None;
            for (_, abc) in &self.as3().abcs {
                if let Some((_, c)) = crate::abc::decomp::find_class(abc, &name) {
                    let ctx = crate::abc::decomp::ctx::Ctx::new(abc, Default::default());
                    next = Some(ctx.names().name_with_ns(abc.instances[c].super_name, false).raw());
                    break;
                }
            }
            match next {
                Some(n) if n == base => return true,
                Some(n) if !n.is_empty() => name = n,
                _ => return false,
            }
        }
        false
    }

    /// AS3 frame scripts the class registers with `addFrameScript`, by zero-based frame.
    pub fn as3_frame_scripts(&self, class: &str) -> std::collections::BTreeMap<i32, String> {
        let as3 = self.as3();
        for (_, abc) in &as3.abcs {
            if let Some((s, c)) = crate::abc::decomp::find_class(abc, class) {
                return crate::abc::decomp::frame_scripts_with(self.as3_index(), abc, s, c, &as3.swf, self.cfg());
            }
        }
        Default::default()
    }

    /// The document-level and per-instance accessibility attributes the class assigns.
    pub fn as3_accessibility(&self, class: &str) -> (Vec<(String, String)>, Vec<crate::abc::decomp::AccItem>) {
        let as3 = self.as3();
        for (_, abc) in &as3.abcs {
            if let Some((s, c)) = crate::abc::decomp::find_class(abc, class) {
                return crate::abc::decomp::accessibility_with(self.as3_index(), abc, s, c, &as3.swf, self.cfg());
            }
        }
        Default::default()
    }

    /// The printable form of a raw dotted class name.
    fn printable_class(class: &str) -> String {
        crate::abc::decomp::names::Dotted::parse_no_suffix(class).printable(&Default::default())
    }

    /// `getCharacterExportFileName`: id, export name, and the class when there is one.
    fn character_export_file(&self, id: u16) -> String {
        let mut s = id.to_string();
        if let Some(e) = self.names.export.get(&id) {
            s.push('_');
            s.push_str(e);
        }
        if let Some([c]) = self.names.classes.get(&id).map(Vec::as_slice) {
            s.push('_');
            s.push_str(&Self::printable_class(c));
        }
        s
    }

    fn character_by_class(&self, class: &str) -> Option<(u16, &'a Tag)> {
        let mut ids: Vec<u16> = self.names.classes.iter().filter(|(_, v)| v.iter().any(|c| c == class)).map(|(&id, _)| id).collect();
        ids.sort_unstable();
        let id = *ids.first()?;
        let mut found = None;
        self.swf.walk(|_, t| {
            if found.is_none() && crate::xfl::model::character_id(t) == Some(id) {
                found = Some(t);
            }
        });
        found.map(|t| (id, t))
    }

    /// The asset file an `[Embed]` of the character names, with its extension.
    fn embed_file(&self, id: u16, tag: &Tag) -> String {
        let ext = match tag.code {
            DEFINE_BINARY_DATA => ".bin".to_string(),
            c if image::is_image(c) => image::Bitmap::read(tag, self.jpeg_tables).map(|b| format!(".{}", b.native_format().ext())).unwrap_or_default(),
            DEFINE_SOUND if tag.body.get(2).is_some_and(|f| f >> 4 == sound::format::MP3) => ".mp3".into(),
            DEFINE_FONT | DEFINE_FONT2 | DEFINE_FONT3 => ".ttf".into(),
            DEFINE_FONT4 => ".cff".into(),
            _ => String::new(),
        };
        let mut stem = self.character_export_file(id);
        if matches!(tag.code, DEFINE_FONT | DEFINE_FONT2 | DEFINE_FONT3) {
            // `FontTag.getCharacterExportFileName` appends the font's name in the tag.
            let name = crate::xfl::text::FontData::read(self.swf, tag).and_then(|f| f.name_in_tag);
            stem = format!("{stem}_{}", name.as_deref().unwrap_or("null"));
        }
        make_file_name(&format!("{stem}{ext}"))
    }

    /// `InstanceInfo.getClassHeaderStr`'s `[Embed(...)]` lines, by raw class name. In FLA
    /// mode only binary data, non-BitmapData images, DefineFont4 and shared characters embed.
    pub fn as3_embeds(&self, fla: bool) -> std::collections::HashMap<String, Vec<String>> {
        let mut out = std::collections::HashMap::new();
        let classes: Vec<String> = self.names.classes.values().flatten().cloned().collect();
        for class in classes {
            let Some((id, tag)) = self.character_by_class(&class) else { continue };
            if fla {
                let shared = self.names.classes.get(&id).is_some_and(|v| v.len() > 1);
                let allowed = match tag.code {
                    DEFINE_BINARY_DATA | DEFINE_FONT4 => true,
                    c if image::is_image(c) => !self.as3_extends(&class, "flash.display.BitmapData"),
                    _ => false,
                };
                if !allowed && !shared {
                    continue;
                }
            }
            let file = self.embed_file(id, tag);
            let src = format!("/_assets/{file}");
            let symbol = format!("[Embed(source=\"/_assets/assets.swf\", symbol=\"symbol{id}\")]");
            let esc = crate::abc::names::escape_as;
            let lines: Vec<String> = match tag.code {
                DEFINE_BINARY_DATA => vec![format!("[Embed(source=\"{src}\", mimeType=\"application/octet-stream\")]")],
                c if image::is_image(c) => vec![format!("[Embed(source=\"{src}\")]")],
                DEFINE_SPRITE => vec![symbol],
                DEFINE_SOUND => {
                    if tag.body.get(2).is_some_and(|f| f >> 4 == sound::format::MP3) {
                        vec![format!("[Embed(source=\"{src}\")]")]
                    } else {
                        vec![symbol]
                    }
                }
                DEFINE_FONT | DEFINE_FONT2 | DEFINE_FONT3 => {
                    let Some(f) = crate::xfl::text::FontData::read(self.swf, tag) else { continue };
                    let mut v = vec![
                        format!("[Embed(source=\"{src}\","),
                        format!("fontName=\"{}\",", esc(f.name_in_tag.as_deref().unwrap_or(""))),
                        format!("fontFamily=\"{}\",", esc(&f.name_tag.clone().or(f.name_in_tag.clone()).unwrap_or_default())),
                        "mimeType=\"application/x-font\",".into(),
                        format!("fontWeight=\"{}\",", if f.bold { "bold" } else { "normal" }),
                        format!("fontStyle=\"{}\",", if f.italic { "italic" } else { "normal" }),
                    ];
                    let chars: Vec<u16> = f.chars().encode_utf16().collect();
                    if !chars.is_empty() {
                        let mut ranges: Vec<String> = Vec::new();
                        let (mut first, mut last) = (chars[0], chars[0]);
                        let push = |a: u16, b: u16, r: &mut Vec<String>| r.push(if a == b { format!("U+{a:04X}") } else { format!("U+{a:04X}-{b:04X}") });
                        for &c in &chars[1..] {
                            if last.wrapping_add(1) != c {
                                push(first, last, &mut ranges);
                                first = c;
                            }
                            last = c;
                        }
                        push(first, last, &mut ranges);
                        v.push(format!("unicodeRange=\"{}\",", ranges.join(",")));
                    }
                    let mut zones = false;
                    self.swf.walk(|_, t| zones |= t.code == DEFINE_FONT_ALIGN_ZONES && t.character_id() == Some(id));
                    v.push(format!("advancedAntiAliasing=\"{zones}\","));
                    v.push("embedAsCFF=\"false\"".into());
                    v.push(")]".into());
                    v
                }
                DEFINE_FONT4 => {
                    let flags = tag.body.get(2).copied().unwrap_or(0);
                    vec![
                        format!("[Embed(source=\"{src}\","),
                        format!("fontName=\"{}\",", esc(&font::font4_name(tag))),
                        "mimeType=\"application/x-font\",".into(),
                        format!("fontWeight=\"{}\",", if flags & 1 != 0 { "bold" } else { "normal" }),
                        format!("fontStyle=\"{}\",", if flags & 2 != 0 { "italic" } else { "normal" }),
                        "embedAsCFF=\"true\"".into(),
                        ")]".into(),
                    ]
                }
                _ => continue,
            };
            out.insert(class, lines);
        }
        out
    }

    /// Script export: one file per script pack, named after its public definition,
    /// with `[Embed]` headers; `fla` is the mode the FLA export runs it in. Returns the
    /// sources and, in FLA mode, the `_assets` files they embed. With `pcode`, method bodies are
    /// p-code and the files are `.pcode`.
    pub fn as3_pack_sources(&self, fla: bool, pcode: bool) -> (Vec<(String, String)>, Vec<(String, Vec<u8>)>) {
        let mut out: Vec<(String, String)> = Vec::new();
        // The raw class names of the packs that carry a public definition, in export order:
        // their `[Embed]` assets are resolved below, where `self` is available again.
        let mut classes: Vec<String> = Vec::new();
        self.for_each_as3_pack(fla, pcode, |p, text, class| {
            out.push((p, text));
            if let Some(class) = class {
                classes.push(class);
            }
        });
        let mut assets: Vec<(String, Vec<u8>)> = Vec::new();
        for class in classes {
            let Some((id, tag)) = self.character_by_class(&class) else { continue };
            if image::is_image(tag.code) && self.as3_extends(&class, "flash.display.BitmapData") {
                continue;
            }
            let file = format!("_assets/{}", self.embed_file(id, tag));
            if assets.iter().any(|a| a.0 == file) {
                continue;
            }
            let data = match tag.code {
                DEFINE_BINARY_DATA => Some(tag.body.get(6..).unwrap_or(&[]).to_vec()),
                c if image::is_image(c) => image::Bitmap::read(tag, self.jpeg_tables).ok().and_then(|b| b.encode(false).ok()).map(|e| e.1),
                DEFINE_FONT4 => font::font4_data(tag).ok().map(<[u8]>::to_vec),
                _ => None,
            };
            if let Some(d) = data {
                assets.push((file, d));
            }
        }
        (out, assets)
    }

    /// Renders every AS3 script pack in export order inside `with_big_stack`, handing each
    /// pack's deduped path, source text and, in FLA mode, its raw class name to `on_pack` as
    /// soon as it is rendered, so a streaming caller never holds more than it asks for.
    fn for_each_as3_pack<F>(&self, fla: bool, pcode: bool, mut on_pack: F)
    where
        F: FnMut(String, String, Option<String>) + Send,
    {
        self.for_each_as3_pack_planned(fla, pcode, |ctx, pack, path, class| {
            let text = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| crate::abc::decomp::script::pack_source(ctx, pack)));
            on_pack(path, text.unwrap_or_else(|_| "/*\r\n * Decompilation error\r\n */\r\n".into()), class);
        });
    }

    /// Walks every AS3 pack in export order, resolving its deduped path with the serial
    /// collision rule before handing it to `on_pack`. No pack is converted here: the callback
    /// decides whether to render it, and unselected packs only contribute their path.
    fn for_each_as3_pack_planned<F>(&self, fla: bool, pcode: bool, mut on_pack: F)
    where
        F: FnMut(&Ctx<'_>, &Pack, String, Option<String>) + Send,
    {
        let ext = if pcode { ".pcode" } else { ".as" };
        let as3 = self.as3();
        let index = self.as3_index().clone();
        let embeds = self.as3_embeds(fla);
        let (version, doc) = (as3.swf.version, as3.swf.doc.clone());
        let mut used: std::collections::HashSet<String> = std::collections::HashSet::new();
        for (_, abc) in &as3.abcs {
            // The settings are taken out of the closure: `self` is not `Sync`, so it cannot
            // cross into the large-stack worker.
            let cfg = crate::abc::decomp::ctx::Config { pcode, file_writer: true, ..self.cfg() };
            let (used_ref, on_pack_ref) = (&mut used, &mut on_pack);
            crate::abc::decomp::with_big_stack(|| {
                let mut ctx = Ctx::new(abc, cfg).with_index(index.clone());
                ctx.swf_version = version;
                ctx.doc = doc.clone();
                ctx.embeds = embeds.clone();
                ctx.fla = fla;
                let names = ctx.names();
                for script in 0..abc.scripts.len() {
                    for pack in crate::abc::decomp::script::packs(&ctx, script) {
                        let (rel, class) = pack_rel_path(abc, script, &pack.traits, &names, &ctx.ids, ext, fla);
                        let path = unique_pack_path(rel, ext, used_ref);
                        on_pack_ref(&ctx, &pack, path, class);
                    }
                }
            });
        }
    }

    /// Render AS3 packs in export order and flush each bounded group to disk. Write AS1/2
    /// scripts afterward. Return the written file count and per-file errors.
    pub(crate) fn write_scripts(&self, dir: &Path) -> (usize, Vec<String>) {
        const PACK_WRITE_BATCH: usize = 12;
        let (mut files, mut errors) = (0usize, Vec::new());
        let mut staged: Vec<(String, String)> = Vec::with_capacity(PACK_WRITE_BATCH);
        self.for_each_as3_pack(false, false, |p, text, _| {
            staged.push((p, text));
            if staged.len() >= PACK_WRITE_BATCH {
                write_staged(&mut staged, dir, &mut files, &mut errors);
            }
        });
        write_staged(&mut staged, dir, &mut files, &mut errors);
        let (f, e) = self.write_as2_scripts(dir);
        files += f;
        errors.extend(e);
        (files, errors)
    }

    /// AS3-only selective export. Resolves every pack's path with the serial collision rule
    /// first, then applies `filter` to all of them and writes only the selected packs.
    ///
    /// `filter` sees each pack's final `.as` path relative to the scripts folder, once, in
    /// serial order, on the caller's thread; a panic in it propagates before anything is
    /// written. Unselected packs are neither converted nor given directories, and no AS1/2
    /// script is written. Output uses the `dir/scripts/...` root.
    ///
    /// Fails before `filter` and before any write when the Stage 1 identifier check cannot
    /// establish order-independent printed identifiers for some parsed ABC: returns zero files
    /// and `AS3 selective export requires order-independent identifiers (ABC n)`, with the
    /// zero-based parsed ordinal of the first such ABC. The check is conservative: unused pooled
    /// strings can reject an ABC, and even a filter that would select nothing fails this way.
    pub fn write_scripts_filtered(&self, dir: &Path, filter: impl Fn(&str) -> bool + Sync) -> (usize, Vec<String>) {
        // A failure here may be a false positive from unused pooled strings, not proof that
        // this ABC actually prints order-dependently; the selective call stays conservative.
        let as3 = self.as3();
        let index = self.as3_index();
        let unverified = as3.abcs.iter().enumerate().find_map(|(abc_index, (_, abc))| (!batch::abc_shard_safe(abc, &index.custom_namespaces(abc))).then_some(abc_index));
        if let Some(abc_index) = unverified {
            return (0, vec![format!("AS3 selective export requires order-independent identifiers (ABC {abc_index})")]);
        }
        const PACK_WRITE_BATCH: usize = 12;
        // Scan-only: no pack is converted, so the full sequence fixes the collision suffixes
        // even for packs the filter rejects.
        let mut planned: Vec<String> = Vec::new();
        self.for_each_as3_pack_planned(false, false, |_ctx, _pack, path, _| planned.push(path));
        let selected: Vec<bool> = planned.iter().map(|p| filter(p)).collect();
        if !selected.iter().any(|&s| s) {
            return (0, Vec::new());
        }
        // Directory preparation runs after the full path plan and only for a non-empty
        // selection; the writes still use the exact logical path the filter saw.
        let selected_paths: Vec<&str> = planned.iter().enumerate().filter_map(|(i, path)| selected[i].then_some(path.as_str())).collect();
        prepare_selected_dirs(&dir.join(Kind::Scripts.dir()), &planned, &selected_paths);
        let (mut files, mut errors) = (0usize, Vec::new());
        let mut staged: Vec<(String, String)> = Vec::with_capacity(PACK_WRITE_BATCH);
        let mut sequence = 0usize;
        self.for_each_as3_pack_planned(false, false, |ctx, pack, _path, _| {
            let at = sequence;
            sequence += 1;
            if !selected.get(at).copied().unwrap_or(false) {
                return;
            }
            let text = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| crate::abc::decomp::script::pack_source(ctx, pack)));
            let text = match text {
                Ok(text) => text,
                // The placeholder file still goes out, but a panicking pack is reported like the
                // batch path reports one, so a caller cannot mistake it for a clean export.
                Err(_) => {
                    errors.push(format!("{}: decompilation error", planned[at]));
                    "/*\r\n * Decompilation error\r\n */\r\n".into()
                }
            };
            staged.push((planned[at].clone(), text));
            if staged.len() >= PACK_WRITE_BATCH {
                write_staged(&mut staged, dir, &mut files, &mut errors);
            }
        });
        write_staged(&mut staged, dir, &mut files, &mut errors);
        (files, errors)
    }

    /// Visits every exported script's AST without building source text: AS3 packs in export
    /// order, then AS1/2 scripts in the textual export's path order. `path` is the script's
    /// `.as` path relative to the scripts folder.
    ///
    /// The visitor runs synchronously on the decompiling stack (the large-stack worker when
    /// one is used), so it can read the borrowed AST but must not keep it. A panic in a pack
    /// or action visitor is reported as an error for that path; the remaining scripts are
    /// still visited, and nothing is written to disk.
    pub fn visit_script_asts<R: Send>(&self, visitor: impl Fn(&str, ScriptAst<'_>) -> R + Sync) -> (Vec<AstVisit<R>>, Vec<String>) {
        let (mut visits, mut errors) = (Vec::new(), Vec::new());
        self.for_each_as3_pack_planned(false, false, |ctx, pack, path, _| {
            let seen = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                crate::abc::decomp::script::inspect_pack(ctx, pack, |ast| visitor(&path, ScriptAst::As3 { ctx, pack, ast }))
            }));
            match seen {
                Ok(value) => visits.push(AstVisit { path, value }),
                Err(_) => errors.push(format!("{path}: decompilation error")),
            }
        });
        let (v, e) = self.visit_as2_scripts(&visitor);
        visits.extend(v);
        errors.extend(e);
        (visits, errors)
    }

    /// Visits the AS1/2 scripts the textual export writes, in the same order and with the same
    /// paths, using the textual mode's action reading and initializer detection.
    pub(crate) fn visit_as2_scripts<R: Send>(&self, visitor: &(impl Fn(&str, ScriptAst<'_>) -> R + Sync)) -> (Vec<AstVisit<R>>, Vec<String>) {
        let (mut visits, mut errors) = (Vec::new(), Vec::new());
        let tree = crate::action::scripts::tree(self.swf);
        for (name, s) in crate::action::scripts::export_paths(&tree) {
            let path = format!("{name}.as");
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.visit_as2_ast(&path, &s, visitor)));
            match r {
                Ok(Ok(value)) => visits.push(AstVisit { path, value }),
                Ok(Err(e)) => errors.push(e),
                Err(_) => errors.push(format!("{path}: decompilation error")),
            }
        }
        (visits, errors)
    }

    /// Runs the AS1/2 AST hook on one script with the textual export's source options. `Err`
    /// when decompilation failed before the hook ran, which the textual path would have
    /// turned into an error comment instead.
    fn visit_as2_ast<R: Send>(&self, path: &str, s: &crate::action::scripts::Source, visitor: &(impl Fn(&str, ScriptAst<'_>) -> R + Sync)) -> std::result::Result<R, String> {
        let names = Names::new(self.swf);
        let empty = crate::action::decomp::uninit::Uninitialized::default();
        let deobfuscate = self.deobfuscate.get();
        let uninit = if crate::action::decomp::is_class_source(self.swf, &names, s) {
            self.as2_fields[usize::from(deobfuscate)].get_or_init(|| crate::action::decomp::swf_uninitialized_with(self.swf, deobfuscate))
        } else {
            &empty
        };
        let res = crate::action::decomp::actions_to_source_with_ast_cfg(
            &s.actions_with(self.swf, deobfuscate),
            s.kind == crate::action::scripts::Kind::DoInitAction,
            s.header.as_deref(),
            "",
            uninit,
            deobfuscate,
            &|_| {},
            |items| ControlFlow::Break(visitor(path, ScriptAst::As2(items))),
        );
        res.ast.ok_or_else(|| format!("{path}: decompilation error"))
    }

    /// Streams the AS1/2 scripts of `export_as2_scripts(false)` to `dir/scripts/`, in the same
    /// order, one rendered text at a time.
    pub(crate) fn write_as2_scripts(&self, dir: &Path) -> (usize, Vec<String>) {
        let (mut files, mut errors) = (0usize, Vec::new());
        let tree = crate::action::scripts::tree(self.swf);
        for (name, s) in crate::action::scripts::export_paths(&tree) {
            let text = self.as2_source(&s);
            match write_exported(dir, Kind::Scripts.dir(), &format!("{name}.as"), text.as_bytes()) {
                Ok(()) => files += 1,
                Err(e) => errors.push(e),
            }
        }
        (files, errors)
    }

    /// Every AS3 script as `package/Name.as`, decompiled.
    pub fn as3_sources(&self) -> Vec<(String, String)> {
        let mut out = Vec::new();
        for (path, abc) in &self.as3().abcs {
            for e in crate::abc::scripts::entries(abc) {
                let mut name: Vec<String> = if e.package.is_empty() { Vec::new() } else { e.package.split('.').map(make_file_name).collect() };
                name.push(make_file_name(&format!("{}.as", e.name)));
                if let Ok(text) = self.script_source(path, &e) {
                    out.push((name.join("/"), text));
                }
            }
        }
        out
    }

    /// Decompiled ActionScript of a script entry of the ABC at `path`.
    pub fn script_source(&self, path: &[usize], e: &crate::abc::scripts::Entry) -> Result<String> {
        let abc = self.abc_at(path)?;
        Ok(crate::abc::decomp::entry_source_with(self.as3_index(), abc, e, &self.as3().swf, self.cfg()))
    }

    /// P-code export: the class outline with each method body as p-code.
    pub fn script_pcode(&self, path: &[usize], e: &crate::abc::scripts::Entry) -> Result<String> {
        let abc = self.abc_at(path)?;
        let cfg = crate::abc::decomp::ctx::Config { pcode: true, ..self.cfg() };
        Ok(crate::abc::decomp::entry_source_with(self.as3_index(), abc, e, &self.as3().swf, cfg))
    }

    pub fn renderer(&self) -> &Renderer<'a> {
        &self.renderer
    }

    fn stem(&self, tag: &Tag, path: &[usize]) -> String {
        match tag.character_id() {
            Some(id) if crate::tags::defines_character(tag.code) => self.names.export_file_name(id),
            _ => format!("stream_{}", path.iter().map(|i| i.to_string()).collect::<Vec<_>>().join("_")),
        }
    }

    fn file_name(&self, tag: &Tag, path: &[usize], ext: &str) -> String {
        make_file_name(&format!("{}.{ext}", self.stem(tag, path)))
    }

    /// Folder name for a timeline character: `DefineSprite_12_ExportName`.
    fn folder_name(&self, tag: &Tag) -> String {
        let id = tag.character_id().unwrap_or(0);
        let mut s = format!("{}_{id}", tag.name());
        if let Some(e) = self.names.export.get(&id) {
            s.push('_');
            s.push_str(e);
        }
        if let Some([c]) = self.names.classes.get(&id).map(Vec::as_slice) {
            s.push('_');
            s.push_str(c);
        }
        make_file_name(&s)
    }

    fn timeline_of(&self, path: &[usize]) -> Option<&'a Timeline> {
        let (_, parents) = path.split_last()?;
        let mut tl = &self.swf.timeline;
        for &i in parents {
            tl = tl.tags.get(i)?.sprite.as_ref()?;
        }
        Some(tl)
    }

    fn sound(&self, tag: &'a Tag, path: &[usize]) -> Result<sound::Sound<'a>> {
        if tag.code == DEFINE_SOUND {
            sound::Sound::from_define_sound(tag)
        } else {
            let tl = self.timeline_of(path).ok_or_else(|| Error::Other("bad tag path".into()))?;
            sound::Sound::from_stream(tl, *path.last().unwrap(), self.swf.frame_rate)
        }
    }

    fn vector(&self, svg: String, png: bool, zoom: f32) -> Result<(&'static str, &'static str, Vec<u8>)> {
        if png {
            Ok(("png", "image/png", raster::png(&svg, zoom)?))
        } else {
            Ok(("svg", "image/svg+xml", svg.into_bytes()))
        }
    }

    /// Exports one tag in its native format: usually one file, several for sprites,
    /// buttons and PNG morph shapes; none when the tag is not an asset.
    pub fn export(&self, path: &[usize], opts: Options) -> Result<Vec<File>> {
        let tag = self.swf.tag(path).ok_or_else(|| Error::Other("no such tag".into()))?;
        let Some(kind) = Kind::of(tag.code) else { return Ok(Vec::new()) };
        let id = tag.character_id().unwrap_or(0);
        let r = &self.renderer;
        let one = |ext: &str, mime: &'static str, data: Vec<u8>| Ok(vec![File { name: self.file_name(tag, path, ext), mime, data }]);
        match kind {
            Kind::Images => {
                let bmp = image::Bitmap::read(tag, self.jpeg_tables)?;
                let (fmt, data) = bmp.encode(opts.png_only)?;
                one(fmt.ext(), fmt.mime(), data)
            }
            Kind::Sounds => {
                let s = self.sound(tag, path)?;
                let k = if opts.wav_only { sound::Kind::Wav } else { s.native_kind() };
                one(k.ext(), k.mime(), s.export(k)?)
            }
            Kind::BinaryData => {
                let data = tag.body.get(6..).unwrap_or(&[]).to_vec();
                if Swf::parse(&data).is_ok() {
                    one("swf", "application/x-shockwave-flash", data)
                } else {
                    one("bin", "application/octet-stream", data)
                }
            }
            Kind::Fonts => {
                let (ext, mime, data, font_name) = if tag.code == DEFINE_FONT4 {
                    ("otf", "font/otf", font::font4_data(tag)?.to_vec(), font::font4_name(tag))
                } else {
                    let f = r.fonts().get(&id).ok_or_else(|| Error::Other("font could not be read".into()))?;
                    // Fonts without glyphs (device fonts) export nothing.
                    if f.glyphs.iter().all(|g| g.shape.is_empty()) {
                        return Ok(Vec::new());
                    }
                    ("ttf", "font/ttf", f.to_ttf(), f.name.clone())
                };
                Ok(vec![File { name: make_file_name(&format!("{}_{font_name}.{ext}", self.stem(tag, path))), mime, data }])
            }
            Kind::Texts if opts.texts_svg => one("svg", "image/svg+xml", r.character_svg(id, 0, BUTTON_UP)?.into_bytes()),
            Kind::Texts => {
                let sep = format!("{NL}--- RECORDSEPARATOR ---{NL}");
                one("txt", "text/plain", text::records(tag, r.fonts())?.join(&sep).into_bytes())
            }
            Kind::Movies => one("flv", "video/x-flv", video::export(self.swf, tag)?),
            Kind::Shapes => {
                let (ext, mime, data) = self.vector(r.character_svg(id, 0, BUTTON_UP)?, opts.shapes_png, opts.zoom())?;
                one(ext, mime, data)
            }
            Kind::MorphShapes if opts.shapes_png => {
                let stem = self.stem(tag, path);
                let mut out = Vec::new();
                for (suffix, ratio) in [("start", 0u16), ("end", 65535)] {
                    let data = raster::png(&r.morph_svg_at(id, ratio)?, opts.zoom())?;
                    out.push(File { name: make_file_name(&format!("{stem}.{suffix}.png")), mime: "image/png", data });
                }
                Ok(out)
            }
            Kind::MorphShapes => one("svg", "image/svg+xml", r.morph_svg(id)?.into_bytes()),
            Kind::Sprites => {
                let dir = self.folder_name(tag);
                let mut out = Vec::new();
                for f in 0..r.frame_count_of(id) {
                    let (ext, mime, data) = self.vector(r.character_svg(id, f, BUTTON_UP)?, !opts.frames_svg, opts.zoom())?;
                    out.push(File { name: format!("{dir}/{}.{ext}", f + 1), mime, data });
                }
                Ok(out)
            }
            Kind::Buttons => {
                let dir = self.folder_name(tag);
                let mut out = Vec::new();
                for (state, name) in BUTTON_FRAMES {
                    let (ext, mime, data) = self.vector(r.character_svg(id, 0, state)?, !opts.frames_svg, opts.zoom())?;
                    out.push(File { name: format!("{dir}/{name}.{ext}"), mime, data });
                }
                Ok(out)
            }
            Kind::Scripts => {
                if crate::abc::tag_abc(tag).is_none() {
                    return Ok(Vec::new());
                }
                let abc = self.abc_at(path)?;
                let ext = if opts.scripts_pcode { "pcode" } else { "as" };
                crate::abc::scripts::entries(abc)
                    .iter()
                    .map(|e| {
                        let mut name: Vec<String> = if e.package.is_empty() { Vec::new() } else { e.package.split('.').map(make_file_name).collect() };
                        name.push(make_file_name(&format!("{}.{ext}", e.name)));
                        let text = if opts.scripts_pcode { self.script_pcode(path, e)? } else { self.script_source(path, e)? };
                        Ok(File { name: name.join("/"), mime: "text/plain", data: text.into_bytes() })
                    })
                    .collect()
            }
            Kind::Frames => Ok(Vec::new()),
        }
    }

    /// Root timeline frames as `frames/<n>.png` (or SVG).
    pub fn export_frames(&self, opts: Options) -> Vec<Result<File>> {
        (0..self.renderer.root_frame_count())
            .map(|f| {
                let (ext, mime, data) = self.vector(self.renderer.frame_svg(f), !opts.frames_svg, opts.zoom())?;
                Ok(File { name: format!("{}.{ext}", f + 1), mime, data })
            })
            .collect()
    }

    /// A preview of a tag, or of the root timeline when `path` is empty.
    pub fn preview(&self, path: &[usize], frame: usize) -> Result<Option<Preview>> {
        let r = &self.renderer;
        let p = |kind, mime, data, text: Option<String>| Preview { kind, mime, data, text, alt_text: None, note: None, frames: 1, frame: 0, frame_rate: self.swf.frame_rate };
        if path.is_empty() {
            let n = r.root_frame_count();
            let f = frame.min(n - 1);
            let mut pv = p("vector", "image/svg+xml", r.frame_svg(f).into_bytes(), None);
            pv.frames = n;
            pv.frame = f;
            return Ok(Some(pv));
        }
        let tag = self.swf.tag(path).ok_or_else(|| Error::Other("no such tag".into()))?;
        let id = tag.character_id().unwrap_or(0);
        Ok(Some(match Kind::of(tag.code) {
            Some(Kind::Images) => {
                let bmp = image::Bitmap::read(tag, self.jpeg_tables)?;
                let native = bmp.native_format();
                let (fmt, data) = bmp.encode(native == image::Format::Jxr)?;
                let mut pv = p("image", fmt.mime(), data, None);
                if let Ok(px) = bmp.pixels() {
                    pv.note = Some(format!("{} × {} px, exports as {}", px.width(), px.height(), native.ext().to_uppercase()));
                }
                pv
            }
            Some(Kind::Sounds) => {
                let s = self.sound(tag, path)?;
                let k = s.playable_kind();
                let mut pv = p("audio", k.mime(), s.export(k)?, None);
                pv.note = Some(format!("{}, {} Hz, exports as {}", crate::info::sound_format(s.format as u32), s.rate(), s.native_kind().ext().to_uppercase()));
                pv
            }
            Some(Kind::Fonts) if tag.code != DEFINE_FONT4 => {
                let Some(f) = r.fonts().get(&id) else { return Ok(None) };
                let chars: String = f.glyphs.iter().filter_map(|g| char::from_u32(g.code as u32)).filter(|c| !c.is_control()).collect();
                let mut pv = p("font", "font/ttf", f.to_ttf(), Some(chars));
                pv.note = Some(format!("{} — {} glyphs", if f.name.is_empty() { "unnamed" } else { &f.name }, f.glyphs.len()));
                pv
            }
            Some(Kind::Fonts) => p("font", "font/otf", font::font4_data(tag)?.to_vec(), None),
            Some(Kind::Texts) => {
                let mut pv = p("vector", "image/svg+xml", r.character_svg(id, 0, BUTTON_UP)?.into_bytes(), None);
                pv.text = Some(text::records(tag, r.fonts())?.join("\n"));
                pv
            }
            Some(Kind::Shapes) => p("vector", "image/svg+xml", r.character_svg(id, 0, BUTTON_UP)?.into_bytes(), None),
            Some(Kind::MorphShapes) => {
                let mut pv = p("vector", "image/svg+xml", r.morph_svg(id)?.into_bytes(), None);
                pv.note = Some("Morphs from the start to the end shape every 2 seconds".into());
                pv
            }
            Some(Kind::Sprites) => {
                let n = r.frame_count_of(id);
                let f = frame.min(n - 1);
                let mut pv = p("vector", "image/svg+xml", r.character_svg(id, f, BUTTON_UP)?.into_bytes(), None);
                pv.frames = n;
                pv.frame = f;
                pv
            }
            Some(Kind::Buttons) => {
                let f = frame.min(3);
                let mut pv = p("vector", "image/svg+xml", r.character_svg(id, 0, BUTTON_FRAMES[f].0)?.into_bytes(), None);
                pv.frames = 4;
                pv.frame = f;
                pv.note = Some(["up", "over", "down", "hit test"][f].to_string() + " state");
                pv
            }
            _ => return Ok(None),
        }))
    }

    /// One AS3 script entry as an `.as` file, or `.pcode` with `pcode`.
    pub fn export_script(&self, path: &[usize], script: &str, pcode: bool) -> Result<File> {
        if let Some(index) = script.strip_prefix("as2:") {
            let index = index.parse().map_err(|_| Error::Other("bad script id".into()))?;
            let s = crate::action::scripts::find(self.swf, path, index).ok_or_else(|| Error::Other("script not found".into()))?;
            let (ext, text) = if pcode { ("pcode", crate::action::pcode::to_pcode(&s.actions_with(self.swf, self.deobfuscate.get()))) } else { ("as", self.as2_source(&s)) };
            return Ok(File { name: make_file_name(&format!("{}.{ext}", s.export_name)), mime: "text/plain", data: text.into_bytes() });
        }
        let pv = self.script_preview(path, script)?;
        let name = pv.note.as_deref().and_then(|n| n.split(' ').nth(1)).unwrap_or("script").rsplit('.').next().unwrap_or("script").to_string();
        let (ext, text) = if pcode { ("pcode", pv.alt_text) } else { ("as", pv.text) };
        Ok(File { name: make_file_name(&format!("{name}.{ext}")), mime: "text/plain", data: text.unwrap_or_default().into_bytes() })
    }

    /// Decompiled ActionScript, with p-code as `alt_text`, of one AS3 script entry (`script` as
    /// `script:trait`) in the DoABC tag at `path`.
    pub fn script_preview(&self, path: &[usize], script: &str) -> Result<Preview> {
        if let Some(index) = script.strip_prefix("as2:") {
            let index = index.parse().map_err(|_| Error::Other("bad script id".into()))?;
            let s = crate::action::scripts::find(self.swf, path, index).ok_or_else(|| Error::Other("script not found".into()))?;
            let pcode = crate::action::pcode::to_pcode(&s.actions_with(self.swf, self.deobfuscate.get()));
            return Ok(Preview {
                kind: "code",
                mime: "text/plain",
                data: Vec::new(),
                text: Some(self.as2_source(&s)),
                alt_text: Some(pcode),
                note: Some(format!("ActionScript 1/2 {}", s.export_name)),
                frames: 1,
                frame: 0,
                frame_rate: self.swf.frame_rate,
            });
        }
        let abc = self.abc_at(path)?;
        let (s, t) = crate::abc::scripts::parse_id(script).ok_or_else(|| Error::Other("bad script id".into()))?;
        let e = crate::abc::scripts::entries(&abc)
            .into_iter()
            .find(|e| e.script == s && e.trait_index == t)
            .ok_or_else(|| Error::Other("script not found".into()))?;
        Ok(Preview {
            kind: "code",
            mime: "text/plain",
            data: Vec::new(),
            text: Some(self.script_source(path, &e)?),
            alt_text: Some(crate::abc::scripts::entry_pcode(abc, &e)),
            note: Some(format!("{} {}, ABC {}.{}", e.kind, e.full_name(), abc.major, abc.minor)),
            frames: 1,
            frame: 0,
            frame_rate: self.swf.frame_rate,
        })
    }

    /// Every asset of the given kinds, as (kind, tag path, result).
    pub fn export_all(&self, kinds: &[Kind], opts: Options) -> Vec<(Kind, Vec<usize>, Result<File>)> {
        let mut out = Vec::new();
        self.swf.walk(|path, t| {
            if let Some(k) = Kind::of(t.code).filter(|&k| k != Kind::Scripts) {
                let empty_stream = k == Kind::Sounds && t.code != DEFINE_SOUND && self.sound(t, path).map_or(true, |s| s.chunks.is_empty());
                if kinds.contains(&k) && !empty_stream {
                    match self.export(path, opts) {
                        Ok(files) => out.extend(files.into_iter().map(|f| (k, path.to_vec(), Ok(f)))),
                        Err(e) => out.push((k, path.to_vec(), Err(e))),
                    }
                }
            }
        });
        if kinds.contains(&Kind::Frames) {
            out.extend(self.export_frames(opts).into_iter().map(|r| (Kind::Frames, Vec::new(), r)));
        }
        if kinds.contains(&Kind::Scripts) {
            let (sources, _) = self.as3_pack_sources(false, opts.scripts_pcode);
            out.extend(sources.into_iter().map(|(name, text)| (Kind::Scripts, Vec::new(), Ok(File { name, mime: "text/plain", data: text.into_bytes() }))));
            out.extend(self.export_as2_scripts(opts.scripts_pcode).into_iter().map(|(p, f)| (Kind::Scripts, p, Ok(f))));
        }
        out
    }

    /// AS1/2 scripts as `.as` (or `.pcode`) files laid out like the AS3 script export.
    pub fn export_as2_scripts(&self, pcode: bool) -> Vec<(Vec<usize>, File)> {
        let tree = crate::action::scripts::tree(self.swf);
        crate::action::scripts::export_paths(&tree)
            .into_iter()
            .map(|(name, s)| {
                let (ext, text) = if pcode { ("pcode", crate::action::pcode::to_pcode(&s.actions_with(self.swf, self.deobfuscate.get()))) } else { ("as", self.as2_source(&s)) };
                (s.tag.clone(), File { name: format!("{name}.{ext}"), mime: "text/plain", data: text.into_bytes() })
            })
            .collect()
    }

    /// Decompiled ActionScript of one AS1/2 script.
    pub fn as2_source(&self, s: &crate::action::scripts::Source) -> String {
        self.as2_source_with(s, &|_| {})
    }

    /// `as2_source` with a tree operation run on the decompiled statements before printing.
    pub fn as2_source_with(&self, s: &crate::action::scripts::Source, op: &(dyn Fn(&crate::abc::decomp::item::List) + Sync)) -> String {
        let deobfuscate = self.deobfuscate.get();
        let fields = self.as2_fields[usize::from(deobfuscate)].get_or_init(|| crate::action::decomp::swf_uninitialized_with(self.swf, deobfuscate));
        crate::action::decomp::source_text_with_cfg(self.swf, s, fields, deobfuscate, op)
    }

    /// Writes `export_all` into `dir/<kind>/…`. Returns written paths and per-asset errors.
    pub fn write_all(&self, dir: &Path, kinds: &[Kind], opts: Options) -> (Vec<PathBuf>, Vec<String>) {
        let (mut written, mut errors) = (Vec::new(), Vec::new());
        for (kind, path, r) in self.export_all(kinds, opts) {
            let p = path.iter().map(|i| i.to_string()).collect::<Vec<_>>().join("/");
            match r {
                Ok(f) => match write_exported(dir, kind.dir(), &f.name, &f.data) {
                    Ok(()) => written.push(dir.join(kind.dir()).join(&f.name)),
                    Err(e) => errors.push(e),
                },
                Err(e) => errors.push(format!("tag {p}: {e}")),
            }
        }
        (written, errors)
    }
}

/// Computes a pack's un-deduped relative path (`pkg/Name<ext>`) and, when `want_class` is set
/// (FLA mode), the raw class name of its last package-level trait. The one path rule of the
/// serial pack export, the streaming writer and the batch shard planner.
pub(crate) fn pack_rel_path(
    abc: &crate::abc::Abc,
    script: usize,
    traits: &[usize],
    names: &crate::abc::decomp::names::Names<'_>,
    ids: &crate::abc::decomp::names::Idents,
    ext: &str,
    want_class: bool,
) -> (String, Option<String>) {
    let mut name = format!("script_{script}");
    let mut package = Vec::new();
    let mut class = None;
    for &t in traits {
        let tn = abc.scripts[script].traits[t].name;
        let k = names.simple_ns_kind(tn);
        if k == crate::abc::ns_kind::PACKAGE || k == crate::abc::ns_kind::PACKAGE_INTERNAL {
            name = names.name(tn, &[], false, true);
            let pkg = names.simple_ns_name(tn).unwrap_or_default();
            package = pkg.printable(ids).split('.').filter(|p| !p.is_empty()).map(make_file_name).collect::<Vec<_>>();
            if want_class {
                class = Some(names.name_with_ns(tn, false).raw());
            }
        }
    }
    package.push(format!("{}{ext}", make_file_name(&name)));
    (package.join("/"), class)
}

/// Assigns `path` a not-yet-used variant (`name_2.ext`, `name_3.ext`, ...), registering the
/// result case-insensitively; the one dedupe rule of the serial and batch pack exports.
pub(crate) fn unique_pack_path(path: String, ext: &str, used: &mut std::collections::HashSet<String>) -> String {
    let mut p = path.clone();
    let mut i = 2;
    while used.contains(&fold_case(&p)) {
        p = format!("{}_{i}{ext}", path.strip_suffix(ext).unwrap_or(&path));
        i += 1;
    }
    used.insert(fold_case(&p));
    p
}

/// Case folding as NTFS and APFS compare names: one character at a time, so `Σ`, `σ` and `ς`
/// all match, and characters whose uppercase is longer (`ß`) stay as they are.
pub fn fold_case(s: &str) -> String {
    s.chars()
        .map(|c| {
            let mut up = c.to_uppercase();
            match (up.next(), up.next()) {
                (Some(u), None) => u,
                _ => c,
            }
        })
        .collect()
}

/// Prepares the parent directories of selected logical pack paths. The full plan supplies the
/// earlier spellings; only a folded prefix with differing component spellings gets its actual
/// resolved-parent identity compared. Write paths stay logical: a case-insensitive parent
/// resolves the requested spelling to the earlier directory, a case-sensitive one gets the
/// requested spelling. An unresolvable parent identity is not treated as an alias: the requested
/// directory is attempted normally, leaving any real I/O failure to the ordinary write error.
pub(crate) fn prepare_selected_dirs(scripts_dir: &Path, full_plan: &[String], selected: &[&str]) {
    if selected.is_empty() {
        return;
    }
    // folded directory prefix -> (raw parent prefix, component) in full-plan order.
    let mut plans: std::collections::HashMap<String, Vec<(String, String)>> = std::collections::HashMap::new();
    for path in full_plan {
        let mut parts = path.split('/');
        parts.next_back();
        let mut parent = String::new();
        for comp in parts {
            let full = if parent.is_empty() { comp.to_string() } else { format!("{parent}/{comp}") };
            plans.entry(fold_case(&full)).or_default().push((parent.clone(), comp.to_string()));
            parent = full;
        }
    }
    // Only prefixes with more than one component spelling need an identity check.
    plans.retain(|_, variants| {
        let Some(first) = variants.first() else { return false };
        variants.iter().any(|other| other.1.as_str() != first.1.as_str())
    });
    let _ = std::fs::create_dir_all(scripts_dir);
    for &path in selected {
        let mut parts = path.split('/');
        parts.next_back();
        let mut prefix = String::new();
        for comp in parts {
            let parent = prefix.clone();
            let current = if prefix.is_empty() { comp.to_string() } else { format!("{prefix}/{comp}") };
            let requested = scripts_dir.join(current.as_str());
            if requested.exists() {
                prefix = current;
                continue;
            }
            let Some(variants) = plans.get(&fold_case(&current)) else {
                let _ = std::fs::create_dir(&requested);
                prefix = current;
                continue;
            };
            let requested_parent = scripts_dir.join(parent.as_str());
            let Ok(parent_id) = std::fs::canonicalize(&requested_parent) else {
                let _ = std::fs::create_dir(&requested);
                prefix = current;
                continue;
            };
            let mut earlier = None;
            for (raw_parent, candidate) in variants {
                let raw = if raw_parent.is_empty() { scripts_dir.to_path_buf() } else { scripts_dir.join(raw_parent.as_str()) };
                let Ok(id) = std::fs::canonicalize(raw) else {
                    continue;
                };
                if id != parent_id {
                    continue;
                }
                earlier = (candidate.as_str() != comp).then_some(candidate.as_str());
                break;
            }
            if let Some(candidate) = earlier {
                let candidate = requested_parent.join(candidate);
                let created = std::fs::create_dir(&candidate).is_ok();
                if !requested.exists() {
                    if created {
                        let _ = std::fs::remove_dir(&candidate);
                    }
                    let _ = std::fs::create_dir(&requested);
                }
            } else {
                let _ = std::fs::create_dir(&requested);
            }
            prefix = current;
        }
    }
}

/// Writes one exported file under `dir/<kind>/`, the `write_all` convention, shared with the
/// batch merge.
pub(crate) fn write_exported(dir: &Path, kind: &str, name: &str, data: &[u8]) -> std::result::Result<(), String> {
    write_target(&dir.join(kind).join(name), data, true)
}

/// Writes `data` to `target`, creating the parent directories first or, on the fast path whose
/// directories a caller already created in serial order, only when the write reports them
/// missing.
fn write_target(target: &Path, data: &[u8], create_parent_first: bool) -> std::result::Result<(), String> {
    let create_and_write = || target.parent().map_or(Ok(()), std::fs::create_dir_all).and_then(|_| std::fs::write(target, data));
    let res = if create_parent_first {
        create_and_write()
    } else {
        match std::fs::write(target, data) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => create_and_write(),
            r => r,
        }
    };
    res.map_err(|e| format!("{}: {e}", target.display()))
}

/// Writing in render order preserves the first spelling of case-folded directories.
fn write_staged(staged: &mut Vec<(String, String)>, dir: &Path, files: &mut usize, errors: &mut Vec<String>) {
    for (p, text) in staged.drain(..) {
        match write_exported(dir, Kind::Scripts.dir(), &p, text.as_bytes()) {
            Ok(()) => *files += 1,
            Err(e) => errors.push(e),
        }
    }
}

/// `write_exported` for a scripts folder whose directories were created ahead in serial
/// order: tries the write first and creates the parent only when it is missing.
pub(crate) fn write_exported_fast(scripts_dir: &Path, name: &str, data: &[u8]) -> std::result::Result<(), String> {
    write_target(&scripts_dir.join(name), data, false)
}
