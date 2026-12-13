//! The raw inventory: every DoABC/DoABC2 tag of an already-parsed [`Swf`], its exact bytes,
//! its parsed [`Abc`] (when it parses) and its script packs, with diagnostics for everything
//! the silent parse path discards. No file is read and nothing is re-decoded: the inventory
//! walks the tags the `Swf` already holds and parses each ABC exactly once.
//!
//! [`InputView`] is the whole public surface: it is constructed inside the crate (typically by
//! the batch wiring, reusing an already-parsed `Swf`) and handed out read-only. The parse
//! records and pass tokens behind it are crate-internal.

use std::sync::atomic::Ordering;
use std::sync::Arc;

use rayon::prelude::*;
use rustc_hash::FxHashMap;
use sha2::{Digest, Sha256};

use super::report::{Coverage, Diagnostic, DiagnosticKind, Location, Stage};
use crate::abc::decomp::script::{self, Pack};
use crate::abc::{tag_name_range, tag_abc, Abc, ParseNotes, Trait, TraitData};
use crate::io::Reader;
use crate::tags::{code, Tag};
use crate::Swf;

/// Which input of a batch an inventory item came from. Assigned by the caller (a batch numbers
/// its manifest entries), so ids are stable within a run and comparable across inputs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct InputId(pub u32);

/// Provenance marker of one inspection pass. Crate-internal: ids expose it only as a value
/// ([`PackId::pass`]), and it is excluded from every comparison, so two passes over the same
/// pack produce equal ids and every set built on them is deterministic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct PassToken(u64);

static NEXT_PASS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

impl PassToken {
    pub(crate) fn next_pass() -> PassToken {
        PassToken(NEXT_PASS.fetch_add(1, Ordering::Relaxed))
    }
}

/// One ABC tag of one input: the input, the tag path the SWF resolves it by, and the ordinal of
/// the tag among the ABC tags in `Swf::walk` order — the same order `parse_abc_tags` and the
/// batch prescan use, so ids line up with existing storage.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AbcId {
    pub input: InputId,
    pub tag_path: Vec<usize>,
    pub ordinal: u32,
}

/// An opaque, `Copy` handle to one script pack of one input: which ABC tag, which script, which
/// pack. The pass token is deliberately not part of `Eq`/`Ord`/`Hash`, so ids from different
/// passes over the same pack compare equal and report comparison stays deterministic; a driver
/// that needs to tell passes apart reads [`PackId::pass`], and [`PackId::same_location`]
/// verifies that two ids name the same raw location regardless of pass. Construction is
/// crate-internal; drivers only receive and compare ids.
#[derive(Debug, Clone, Copy)]
pub struct PackId {
    input: InputId,
    abc_ordinal: u32,
    script: usize,
    pack: usize,
    token: PassToken,
}

impl PackId {
    pub(crate) fn new(abc: &AbcId, script: usize, pack: usize, token: PassToken) -> PackId {
        PackId { input: abc.input, abc_ordinal: abc.ordinal, script, pack, token }
    }

    pub fn input(&self) -> InputId {
        self.input
    }

    /// Ordinal of the ABC tag among the input's ABC tags (see [`AbcId`]).
    pub fn abc_ordinal(&self) -> u32 {
        self.abc_ordinal
    }

    pub fn script(&self) -> usize {
        self.script
    }

    pub fn pack(&self) -> usize {
        self.pack
    }

    /// The pass that produced this id, as a plain value for grouping and provenance.
    pub fn pass(&self) -> u64 {
        self.token.0
    }

    /// Whether the two ids name the same raw location, whatever pass produced them.
    pub fn same_location(&self, other: &PackId) -> bool {
        self.input == other.input && self.abc_ordinal == other.abc_ordinal && self.script == other.script && self.pack == other.pack
    }

    /// Whether the two ids refer to different inputs (different SWFs of a batch).
    pub fn crosses_input(&self, other: &PackId) -> bool {
        self.input != other.input
    }
}

impl PartialEq for PackId {
    fn eq(&self, other: &Self) -> bool {
        self.same_location(other)
    }
}
impl Eq for PackId {}

impl std::hash::Hash for PackId {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.input.hash(state);
        self.abc_ordinal.hash(state);
        self.script.hash(state);
        self.pack.hash(state);
    }
}
impl Ord for PackId {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (self.input, self.abc_ordinal, self.script, self.pack).cmp(&(other.input, other.abc_ordinal, other.script, other.pack))
    }
}
impl PartialOrd for PackId {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// The stable identity of an input: its batch-assigned id and the caller's key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InputIdentity<'a> {
    pub id: InputId,
    pub key: &'a str,
}

/// Storage record of one ABC tag (crate-internal); [`AbcView`] is the public view over it.
#[derive(Debug)]
pub(crate) struct AbcRecord {
    pub id: AbcId,
    /// The DoABC2 name, when the tag carries one.
    pub name: Option<String>,
    /// The exact original bytes of the DoABC2 name as `(start, len)` into the tag body, when
    /// the tag carries a terminated one. The lossy decoding of these bytes is `name`.
    pub name_raw_range: Option<(usize, usize)>,
    /// The slot of this tag's parsed ABC in [`InputView::parsed`]; `None` when the payload is
    /// not a parsable ABC. All pushes into `parsed` happen during [`InputView::collect`],
    /// before any index is built and any address is handed out, and the vec is never
    /// repacked — the AST index keys entries by these addresses.
    pub parsed_slot: Option<usize>,
    /// What the instrumented parse recorded: counts, EOF points, out-of-range or duplicate
    /// method/body references, trailing bytes.
    pub notes: ParseNotes,
    /// Why the payload did not parse, when it did not.
    pub parse_error: Option<String>,
    /// Whether a reference outside its pool was found anywhere in the tag's script, trait or
    /// initializer records (script init, trait method/class, instance iinit, class cinit) —
    /// the reads the decompiler's own index performs unguarded, so absence of further
    /// evidence is not trustworthy while this is set.
    pub ref_damaged: bool,
    /// Whether the class-reference preflight failed: a `TraitData::Class` trait points
    /// outside its pool, so `Ctx::new` (pack enumeration) and every runtime `Ctx` built from
    /// this ABC would walk the dangling class and panic. Distinct from [`AbcRecord::ref_damaged`]:
    /// a dangling method reference is guarded in `AbcIndex` and the ABC stays analyzable, this
    /// one blocks all pack enumeration and execution for the tag. Healthy zero-pack and
    /// method-damaged ABCs keep this `false`.
    pub enumeration_blocked: bool,
    pub packs: Vec<PackRecord>,
}

/// One script pack as stored: the decompiler's own [`Pack`] (script, trait indices, simplicity)
/// plus the output path the planning phase attaches once its safety proof has run
/// (crate-internal; [`PackView`] is the public view).
#[derive(Debug)]
pub(crate) struct PackRecord {
    pub id: PackId,
    pub pack: Pack,
    /// Set during planning, after the order-independence check; `None` before that.
    pub path: Option<String>,
}

/// Storage of parsed ABCs inside [`InputView`].
#[derive(Debug)]
enum ParsedStore {
    /// Standalone single-input path (`InputView::with_input_id`): ABCs live directly in this
    /// vec so `into_parsed_abc_tags` moves them without changing element addresses.
    Owned(Vec<(Vec<usize>, Abc)>),
    /// Shared cross-side dedup path (`InputView::collect_pair`): identical raw DoABC payloads
    /// across `old` and `new` share a single `Arc<Abc>`.
    Shared(Vec<(Vec<usize>, Arc<Abc>)>),
}

impl ParsedStore {
    fn get(&self, slot: usize) -> Option<&Abc> {
        match self {
            Self::Owned(v) => Some(&v.get(slot)?.1),
            Self::Shared(v) => Some(v.get(slot)?.1.as_ref()),
        }
    }

    fn into_owned(self) -> Vec<(Vec<usize>, Abc)> {
        match self {
            Self::Owned(v) => v,
            Self::Shared(v) => v
                .into_iter()
                .map(|(path, abc)| (path, Arc::try_unwrap(abc).unwrap_or_else(|a| (*a).clone())))
                .collect(),
        }
    }
}

/// The public view of one ABC tag: identity, raw bytes from the `Swf`, the parsed model, and
/// what the instrumented parse recorded.
#[derive(Debug, Clone)]
pub struct AbcView<'a> {
    id: AbcId,
    tag: &'a Tag,
    record: &'a AbcRecord,
    /// The inventory's parsed storage, borrowed for as long as the record.
    parsed: &'a ParsedStore,
    /// Whether the input's container/decompression was short of its declared size — the one
    /// input-level condition that untrusts a tag's own clean parse (the bytes behind the
    /// declared end never existed). Cloned into every view from [`InputView`].
    short_container: bool,
}

impl<'a> AbcView<'a> {
    pub fn id(&self) -> &AbcId {
        &self.id
    }

    /// The tag path from the root timeline through sprites, as `Swf::tag` resolves it.
    pub fn tag_path(&self) -> &[usize] {
        &self.id.tag_path
    }

    /// 72 (DoABC) or 82 (DoABC2).
    pub fn tag_code(&self) -> u16 {
        self.tag.code
    }

    /// The DoABC2 flags word; `None` for DoABC or a tag body too short to hold it.
    pub fn flags(&self) -> Option<u32> {
        if self.tag.code != code::DO_ABC2 {
            return None;
        }
        Reader::new(&self.tag.body).u32().ok()
    }

    /// The DoABC2 name; `None` for DoABC or a payload whose name is not readable.
    pub fn name(&self) -> Option<&'a str> {
        self.record.name.as_deref()
    }

    /// The exact original bytes of the DoABC2 name, as `(start, len)` into
    /// [`AbcView::raw_tag`]; the string [`AbcView::name`] returns is the lossy UTF-8 decoding
    /// of `raw_tag()[start..start+len]`. `None` for DoABC or a payload whose name is not
    /// readable.
    pub fn name_raw_range(&self) -> Option<(usize, usize)> {
        self.record.name_raw_range
    }

    /// What the instrumented parse recorded for this tag: counts, EOF points, out-of-range or
    /// duplicate method/body references, trailing bytes, and the pool-string entries whose
    /// bytes were not valid UTF-8 (index, offset and length into the raw ABC —
    /// [`AbcView::raw_abc`] when the tag is not a cut-off DoABC2).
    pub fn notes(&self) -> &ParseNotes {
        &self.record.notes
    }

    /// Whether the absence of diagnostics for a region of this tag is trustworthy evidence
    /// that the region is intact. Conservative: `false` as soon as anything before the method
    /// bodies is unreadable, damaged or unverified — a failed parse, a truncated tag, a
    /// truncated body section, out-of-range or duplicate method/body references, an
    /// initializer or trait reference outside its pool (script init, instance iinit, class
    /// cinit, trait method/class), a short-container or decompression warning on the input
    /// (the bytes behind the declared end never existed, so "no diagnostics there" is
    /// meaningless). `true` only for a cleanly parsed tag whose container is intact. Trailing
    /// data after the last parsed section does not by itself untrust the sections before it,
    /// and is itself reported.
    pub fn absence_trustworthy(&self) -> bool {
        !self.tag_truncated()
            && self.record.parse_error.is_none()
            && self.record.notes.body_truncated_at.is_none()
            && self.record.notes.method_out_of_range.is_empty()
            && self.record.notes.duplicate_method_bodies.is_empty()
            && !self.record.ref_damaged
            && !self.short_container
    }

    /// The full raw tag body, byte-exact, bad payloads included.
    pub fn raw_tag(&self) -> &'a [u8] {
        &self.tag.body
    }

    /// The exact ABC bytes within the tag body; `None` for a DoABC2 whose flags/name header
    /// cannot be walked — including a name run to EOF, whose offset after it is not
    /// trustable — the raw tag body is still available through [`AbcView::raw_tag`].
    pub fn raw_abc(&self) -> Option<&'a [u8]> {
        // Strict on purpose: the manifest must not present ABC bytes whose location rests on
        // an EOF-terminated name. The legacy lenient read stays in `tag_abc` for exports.
        match self.tag.code {
            code::DO_ABC => Some(&self.tag.body[..]),
            code::DO_ABC2 => tag_name_range(self.tag).map(|(s, l)| &self.tag.body[s + l + 1..]),
            _ => None,
        }
    }

    /// The parsed ABC; `None` when the payload did not parse (see [`AbcView::parse_error`]).
    /// Method bodies are read through it directly (`abc.bodies`, `abc.body_of`).
    pub fn abc(&self) -> Option<&'a Abc> {
        self.parsed.get(self.record.parsed_slot?)
    }

    pub fn parse_error(&self) -> Option<&'a str> {
        self.record.parse_error.as_deref()
    }

    /// Whether the tag stream cut this tag off (`Tag::declared_len`/`error`).
    pub fn tag_truncated(&self) -> bool {
        self.tag.declared_len.is_some() || self.tag.error.is_some()
    }

    /// Whether the class-reference preflight failed for this ABC: a `TraitData::Class` trait
    /// points outside its pool, so pack enumeration and every runtime `Ctx` for this tag
    /// would panic; the tag's packs were skipped and only its raw/parsed evidence is
    /// available. Distinct from reference damage the type index guards (`AbcView::abc` stays
    /// usable there); a healthy zero-pack ABC reads `false`.
    pub(crate) fn enumeration_blocked(&self) -> bool {
        self.record.enumeration_blocked
    }

    /// The manifest completeness of this one tag: `Complete` only when the payload parsed, the
    /// tag stream did not cut it off, the parse recorded no structural damage (truncated body
    /// section, out-of-range or duplicate method/body references), and — for a DoABC2 — the
    /// flags/name header was readable (an unreadable header leaves the ABC payload location
    /// unknown); `Partial` otherwise — the raw bytes stay available either way.
    pub fn coverage(&self) -> Coverage {
        if record_damaged(self.record) || !self.absence_trustworthy() {
            Coverage::Partial
        } else {
            Coverage::Complete
        }
    }

    /// How many packs the inventory enumerated for this tag.
    pub fn pack_count(&self) -> usize {
        self.record.packs.len()
    }
}

/// The public view of one script pack: its opaque id, the ABC it belongs to, the decompiler's
/// own [`Pack`] record, and the planned output path once the planning phase's safety proof has
/// established it. Holds no borrow of the inventory, so a driver can rebuild views for its own
/// prepared state; construction is crate-internal.
#[derive(Debug, Clone)]
pub struct PackView<'a> {
    id: PackId,
    abc_id: AbcId,
    abc: &'a Abc,
    pack: Pack,
    path: Option<String>,
}

impl<'a> PackView<'a> {
    /// Crate-internal constructor for drivers that hold the prepared state themselves: an id,
    /// the ABC identity, the parsed ABC, a borrow of the existing pack record, and the planned
    /// path (`None` before the planning safety proof).
    pub(crate) fn new(id: PackId, abc_id: AbcId, abc: &'a Abc, pack: &Pack, path: Option<&str>) -> PackView<'a> {
        PackView { id, abc_id, abc, pack: pack.clone(), path: path.map(str::to_owned) }
    }

    pub fn id(&self) -> PackId {
        self.id
    }

    pub fn abc_id(&self) -> &AbcId {
        &self.abc_id
    }

    pub fn abc(&self) -> &'a Abc {
        self.abc
    }

    /// The raw pack record: script ordinal, trait indices into `abc.scripts[script].traits`,
    /// and whether the script has exactly one public definition.
    pub fn pack(&self) -> &Pack {
        &self.pack
    }

    /// The output path planned for this pack, `None` until the planning phase's safety proof
    /// (the order-independence check) has run for it.
    pub fn path(&self) -> Option<&str> {
        self.path.as_deref()
    }

    /// The raw script: init method and all traits.
    pub fn script_info(&self) -> &'a crate::abc::Script {
        self.abc.scripts.get(self.pack.script).expect("pack record references a script of its own ABC")
    }
}

/// The raw inventory of one input. The inspection driver constructs this view before
/// invoking the caller's selector. Its accessors expose the SWF, the original ABC tag
/// payloads, and the packs discovered from the parsed ABCs. The driver reuses those ABCs
/// when it executes the selection.
pub struct InputView<'a> {
    id: InputId,
    key: String,
    swf: &'a Swf,
    pass: PassToken,
    abcs: Vec<AbcRecord>,
    /// The parsed ABCs, in tag order (one slot per record with `parsed_slot = Some`).
    parsed: ParsedStore,
    diagnostics: Vec<Diagnostic>,
    /// Untraversable `DefineSprite` tags (`tag.sprite.is_none()`): `(tag_path, sha256(tag.body))`.
    untraversable_sprites: Vec<(Vec<usize>, [u8; 32])>,
    /// Whether the container/decompression came up short of its declared size (any
    /// `Swf::warnings` entry that says bytes were missing). Drives the input's coverage and
    /// the per-tag [`AbcView::absence_trustworthy`].
    short_container: bool,
}

static NEXT_INPUT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

impl<'a> InputView<'a> {
    /// Builds the inventory of `swf` with a process-unique input id (0, 1, ... in build order).
    pub(crate) fn build(key: impl Into<String>, swf: &'a Swf) -> InputView<'a> {
        let id = NEXT_INPUT.fetch_add(1, Ordering::Relaxed) as u32;
        Self::with_input_id(InputId(id), key, swf)
    }

    /// Builds the inventory with a caller-assigned input id, so a batch keeps manifest order.
    pub(crate) fn with_input_id(id: InputId, key: impl Into<String>, swf: &'a Swf) -> InputView<'a> {
        // The container/decompression warnings the reader itself produced (bytes missing from
        // the declared size). Everything else — parse damage, truncation — is handled per tag.
        let short_container = swf.warnings.iter().any(|w| {
            w.starts_with("zlib stream ended early")
                || w.starts_with("LZMA stream ended early")
                || w.starts_with("decompressed ")
                || w.starts_with("file is ")
        });
        let mut inv = InputView {
            id,
            key: key.into(),
            swf,
            pass: PassToken::next_pass(),
            abcs: Vec::new(),
            parsed: ParsedStore::Owned(Vec::new()),
            diagnostics: Vec::new(),
            untraversable_sprites: Vec::new(),
            short_container,
        };
        inv.collect();
        inv
    }

    /// Collects `old` and `new` inventories together, deduplicating identical raw DoABC/DoABC2
    /// payloads across both sides and parsing/preflighting/pack-enumerating each unique ABC
    /// payload once (in parallel when `parallel` is `true`).
    pub(crate) fn collect_pair<'b>(
        old_id: InputId,
        old_swf: &'a Swf,
        new_id: InputId,
        new_swf: &'b Swf,
        parallel: bool,
    ) -> (InputView<'a>, InputView<'b>, PairRawDedup) {
        let old_scan = scan_swf_tags(old_id, old_swf);
        let new_scan = scan_swf_tags(new_id, new_swf);

        // Deduplicate raw ABC payloads across both sides by (128-bit hash, length) + exact bytes.
        let mut unique_payloads: Vec<&[u8]> = Vec::new();
        let mut by_hash: FxHashMap<(u128, usize), Vec<usize>> = FxHashMap::default();
        let old_tag_unique: Vec<Option<usize>> = old_scan
            .tags
            .iter()
            .map(|t| t.raw_abc.map(|data| intern_raw_abc(data, &mut unique_payloads, &mut by_hash)))
            .collect();
        let new_tag_unique: Vec<Option<usize>> = new_scan
            .tags
            .iter()
            .map(|t| t.raw_abc.map(|data| intern_raw_abc(data, &mut unique_payloads, &mut by_hash)))
            .collect();

        let unique_parsed: Vec<UniqueAbcParsed> = if parallel && unique_payloads.len() > 1 {
            unique_payloads
                .par_iter()
                .map(|&data| parse_and_validate_abc(data))
                .collect()
        } else {
            unique_payloads
                .iter()
                .map(|&data| parse_and_validate_abc(data))
                .collect()
        };

        let old_inv = materialize_view(old_id, old_swf, old_scan, &old_tag_unique, &unique_parsed);
        let new_inv = materialize_view(new_id, new_swf, new_scan, &new_tag_unique, &unique_parsed);
        let dedup = PairRawDedup {
            unique_abcs: unique_parsed.into_iter().map(|u| u.abc).collect(),
            old_unique_of_ordinal: old_tag_unique,
            new_unique_of_ordinal: new_tag_unique,
        };
        (old_inv, new_inv, dedup)
    }

    /// Untraversable `DefineSprite` tags (`tag.sprite.is_none()`): `(tag_path, sha256(tag.body))`.
    pub(crate) fn untraversable_sprites(&self) -> &[(Vec<usize>, [u8; 32])] {
        &self.untraversable_sprites
    }

    pub fn identity(&self) -> InputIdentity<'_> {
        InputIdentity { id: self.id, key: &self.key }
    }

    /// The SWF this inventory was built from, with its own warnings, tags and trailers.
    pub fn swf(&self) -> &'a Swf {
        self.swf
    }

    /// The ABC tags in walk order, unparsable payloads included.
    pub fn abcs(&self) -> impl Iterator<Item = AbcView<'_>> + '_ {
        self.abcs.iter().filter_map(|r| self.abc_view(r.id.ordinal))
    }

    /// The borrowed view of one ABC tag, by ordinal.
    pub fn abc_view(&self, ordinal: u32) -> Option<AbcView<'_>> {
        let record = self.abcs.get(ordinal as usize)?;
        let tag = self.swf.tag(&record.id.tag_path)?;
        Some(AbcView { id: record.id.clone(), tag, record, parsed: &self.parsed, short_container: self.short_container })
    }

    /// Every pack view, in (abc ordinal, script, pack) order.
    pub fn packs(&self) -> impl Iterator<Item = PackView<'_>> + '_ {
        self.abcs.iter().flat_map(move |rec| {
            rec.packs.iter().filter_map(move |pr| {
                let abc = self.abc_of(rec)?;
                Some(self.pack_view_of(pr, abc, rec))
            })
        })
    }

    /// The borrowed view of one pack, by its opaque id.
    pub fn pack_view(&self, id: &PackId) -> Option<PackView<'_>> {
        let rec = self.abcs.get(id.abc_ordinal as usize)?;
        let index = rec.packs.binary_search_by_key(&(id.script(), id.pack()), |p| (p.id.script(), p.id.pack())).ok()?;
        let pr = &rec.packs[index];
        if pr.id != *id { return None; }
        let abc = self.abc_of(rec)?;
        Some(self.pack_view_of(pr, abc, rec))
    }

    /// The parsed ABC of a record, borrowed from the inventory's own storage — the addresses
    /// here are the ones the AST index is keyed by.
    fn abc_of(&self, rec: &AbcRecord) -> Option<&Abc> {
        self.parsed.get(rec.parsed_slot?)
    }

    /// Attaches the output path planning computed for a pack, after its safety proof. Returns
    /// whether the id names a pack of this inventory.
    pub fn set_pack_path(&mut self, id: &PackId, path: impl Into<String>) -> bool {
        let Some(rec) = self.abcs.get_mut(id.abc_ordinal as usize) else { return false };
        let Ok(index) = rec.packs.binary_search_by_key(&(id.script(), id.pack()), |p| (p.id.script(), p.id.pack())) else { return false };
        let pr = &mut rec.packs[index];
        if pr.id != *id { return false; }
        pr.path = Some(path.into());
        true
    }

    /// The manifest completeness of this input: `Complete` only when the tag stream ran to its
    /// End tag, no tag was truncated, the container/decompression was not short of its
    /// declared size, no nested sprite was untraversable, and every ABC parsed without
    /// structural damage (truncated body sections, out-of-range or duplicate method/body
    /// references included); `Partial` otherwise — the raw bytes of whatever was cut off are
    /// still in the inventory.
    pub fn coverage(&self) -> Coverage {
        let intact = self.swf.timeline.has_end
            && !self.short_container
            && !self.diagnostics.iter().any(|d| matches!(d.kind, DiagnosticKind::TagTruncated | DiagnosticKind::SpriteUntraversable))
            && self.abcs.iter().all(|r| !record_damaged(r));
        if intact {
            Coverage::Complete
        } else {
            Coverage::Partial
        }
    }

    /// The diagnostics collected while building: input/tag completeness from the SWF's own
    /// warnings, truncation and trailers, parse failures, and out-of-range or duplicate
    /// references. Drivers collect their own diagnostics alongside.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Moves the parsed storage out for the batch path: the same `(tag path, Abc)` list
    /// `export::parse_abc_tags` would produce, minus the ABCs that did not parse, which stay
    /// represented in this inventory's records and diagnostics.
    ///
    /// The `Abc` values keep their addresses: they were pushed into `parsed` once during
    /// [`InputView::collect`] and planning may already have keyed the AST index by their
    /// addresses, so the inventory's own vec is handed over by value — no per-ABC move ever
    /// happens between the index build and this handover.
    pub(crate) fn into_parsed_abc_tags(self) -> (Vec<(Vec<usize>, Abc)>, Vec<Diagnostic>) {
        (self.parsed.into_owned(), self.diagnostics)
    }

    fn pack_view_of<'v>(&'v self, pr: &'v PackRecord, abc: &'v Abc, rec: &'v AbcRecord) -> PackView<'v> {
        PackView::new(pr.id, rec.id.clone(), abc, &pr.pack, pr.path.as_deref())
    }

    /// Walks the SWF once: one ABC record per DoABC/DoABC2 tag (parse failures included, bad
    /// payloads included), packs per parsed ABC, and completeness diagnostics from the SWF's
    /// own warnings, untraversable sprites, truncated tags and trailers. Every parsed ABC is
    /// pushed into `parsed` here and the vec is finished before it is ever read — this is the
    /// only place that fills the storage the AST index is addressed by.
    fn collect(&mut self) {
        let swf = self.swf;
        for w in &swf.warnings {
            self.diagnostics.push(Diagnostic::new(Stage::Input, DiagnosticKind::SwfWarning, Location::input(self.id), w.clone()));
        }
        if !swf.timeline.trailer.is_empty() {
            self.diagnostics.push(Diagnostic::new(Stage::Input, DiagnosticKind::TrailerBytes, Location::input(self.id), format!("{} trailing bytes after the root End tag", swf.timeline.trailer.len())));
        }
        let mut pending: Vec<AbcRecord> = Vec::new();
        swf.walk(|path, t| {
            self.sprite_diagnostics(path, t);
            if t.error.is_some() {
                let msg = format!("{} at 0x{:x}: {}", t.name(), t.offset, t.error.as_deref().unwrap_or_default());
                self.diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::TagTruncated, Location::tag(self.id, path.to_vec()), msg));
            }
            if t.code != code::DO_ABC && t.code != code::DO_ABC2 {
                return;
            }
            let abc_ordinal = pending.len() as u32;
            let id = AbcId { input: self.id, tag_path: path.to_vec(), ordinal: abc_ordinal };
            // The inspection reader is strict where the legacy `tag_abc` is not: a DoABC2
            // name run to EOF (no NUL in the tag body) leaves the offset of the ABC payload
            // untrustable — an offset shift moves every byte after it. Such a tag stays in
            // the inventory as raw bytes, exactly like an unreadable header.
            let header = match tag_abc(t) {
                Some((data, name)) if t.code != code::DO_ABC2 || tag_name_range(t).is_some() => Some((data, name)),
                _ => None,
            };
            let record = match header {
                None => AbcRecord {
                    id,
                    name: None,
                    name_raw_range: None,
                    parsed_slot: None,
                    notes: ParseNotes::default(),
                    parse_error: Some("DoABC2 flags/name header is not readable".into()),
                    ref_damaged: false,
                    enumeration_blocked: false,
                    packs: Vec::new(),
                },
                Some((data, name)) => {
                    // The strict match above guarantees the NUL is present for DoABC2.
                    let name_raw_range = tag_name_range(t);
                    let (parsed, notes) = Abc::parse_with_notes(data);
                    let (parsed, parse_error) = match parsed {
                        Ok(a) => (Some(a), None),
                        Err(e) => (None, Some(e.to_string())),
                    };
                    // The ABC goes into the inventory's `parsed` storage — the vec the batch
                    // path later takes by value, so the address planning and the AST index
                    // see is final from here on.
                    let parsed_slot = parsed.map(|abc| {
                        let ParsedStore::Owned(vec) = &mut self.parsed else {
                            unreachable!("InputView::collect only runs on Owned storage");
                        };
                        let slot = vec.len();
                        vec.push((path.to_vec(), abc));
                        slot
                    });
                    let (packs, ref_damaged, enumeration_blocked) = match parsed_slot {
                        Some(slot) => {
                            let ParsedStore::Owned(vec) = &self.parsed else {
                                unreachable!("InputView::collect only runs on Owned storage");
                            };
                            build_packs(&vec[slot].1, &id, self.pass, &mut self.diagnostics)
                        }
                        None => (Vec::new(), false, false),
                    };
                    AbcRecord { id, name, name_raw_range, parsed_slot, notes, parse_error, ref_damaged, enumeration_blocked, packs }
                }
            };
            self.push_record_diagnostics(&record);
            pending.push(record);
        });
        self.abcs = pending;
    }

    /// Diagnostics for a nested DefineSprite the reader could not traverse: a body too short
    /// for its id/frame-count header, a `None` timeline at the depth limit (that sprite's
    /// whole child tag stream — ABC tags included — is invisible to the walk), and a sprite
    /// timeline that never reached an End tag. Located at the sprite's own tag path, with the
    /// concrete reason in the message; the walk itself is unchanged.
    fn sprite_diagnostics(&mut self, path: &[usize], t: &Tag) {
        let Some(s) = &t.sprite else {
            // A DefineSprite with no parsed timeline either fell under the depth limit or has
            // a body too small for the 4-byte id/frame-count header (Timeline::parse inside
            // `Swf::parse` leaves it None in both cases).
            if t.code == code::DEFINE_SPRITE {
                self.untraversable_sprites.push((path.to_vec(), Sha256::digest(&t.body).into()));
                let msg = if t.body.len() < 4 {
                    format!("sprite at {path:?} body is {} bytes, too small for its id/frame-count header", t.body.len())
                } else {
                    format!("sprite at {path:?} was not parsed (nesting depth limit)")
                };
                self.diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::SpriteUntraversable, Location::tag(self.id, path.to_vec()), msg));
            }
            return;
        };
        if !s.has_end {
            let msg = format!("sprite at {path:?} has no End tag");
            self.diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::SpriteUntraversable, Location::tag(self.id, path.to_vec()), msg));
        }
        if !s.trailer.is_empty() {
            let msg = format!("sprite at {path:?} holds {} bytes after its End tag", s.trailer.len());
            self.diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::TrailerBytes, Location::tag(self.id, path.to_vec()), msg));
        }
    }

    /// Diagnostics for what one ABC's parse recorded.
    fn push_record_diagnostics(&mut self, record: &AbcRecord) {
        let loc_abc = Location::abc(record.id.input, record.id.tag_path.clone(), record.id.ordinal);
        if let Some(e) = &record.parse_error {
            self.diagnostics.push(Diagnostic::new(Stage::Abc, DiagnosticKind::AbcParseFailed, loc_abc.clone(), e.clone()));
        }
        if let Some(i) = record.notes.body_truncated_at {
            self.diagnostics.push(Diagnostic::new(Stage::Abc, DiagnosticKind::BodiesTruncated, loc_abc.clone(), format!("body section truncated at body {i} of {}", record.notes.body_count_declared)));
        }
        if record.notes.trailing_bytes > 0 {
            self.diagnostics.push(Diagnostic::new(Stage::Abc, DiagnosticKind::AbcTrailingData, loc_abc.clone(), format!("{} bytes after the last parsed item", record.notes.trailing_bytes)));
        }
        for (body_i, method) in &record.notes.method_out_of_range {
            self.diagnostics.push(Diagnostic::new(Stage::Body, DiagnosticKind::MethodOutOfRange, Location::body(record.id.input, record.id.tag_path.clone(), record.id.ordinal, *method, Some(*body_i), None), format!("body {body_i} references method {method} of {}", record.notes.method_count)));
        }
        for (body_i, method) in &record.notes.duplicate_method_bodies {
            self.diagnostics.push(Diagnostic::new(Stage::Body, DiagnosticKind::DuplicateMethodBody, Location::body(record.id.input, record.id.tag_path.clone(), record.id.ordinal, *method, Some(*body_i), None), format!("body {body_i} is a second body for method {method}; parsing keeps the last one")));
        }
        if record.parsed_slot.is_some() && !record.enumeration_blocked && record.packs.is_empty() {
            self.diagnostics.push(Diagnostic::new(Stage::Abc, DiagnosticKind::ZeroPacks, loc_abc, "the ABC parses but defines no scripts, so it yields no packs"));
        }
    }
}

/// Whether one ABC record carries structural damage: a failed parse, a truncated body section,
/// or method/body references outside or across the pools they index (bodies, script/instance/
/// class initializers, trait method/class references). Lossy constant-pool strings are not
/// damage — their exact original bytes are recorded in the notes.
fn record_damaged(r: &AbcRecord) -> bool {
    r.parse_error.is_some()
        || r.notes.body_truncated_at.is_some()
        || !r.notes.method_out_of_range.is_empty()
        || !r.notes.duplicate_method_bodies.is_empty()
        || r.ref_damaged
}

/// Preflights class references, then enumerates script packs with the decompiler's own
/// `ScriptInfo.getPacks` over a bare `Ctx`. Once enumeration is safe, it also validates
/// initializer and method references in scripts, instances and classes. Returns the packs,
/// whether any reference was invalid, and whether the class check blocked enumeration.
/// A blocked ABC receives the class diagnostics and retains its parse notes. The remaining
/// reference checks run only on enumerable ABCs.
///
/// The preflight runs first, without a `Ctx`: `Ctx::new` computes the colliding-name set by
/// walking every class trait straight into `instances[class]`/`classes[class]`
/// (`usages::colliding_multinames`, following method bodies into their body traits), so
/// building it before the check would panic the inventory on exactly the damage this module
/// exists to report. On a preflight failure the packs are not enumerated (pack ids and paths
/// need the `Ctx` traversal); the ABC stays parsed and listed, the dangling references are
/// diagnosed, both `ref_damaged` and `enumeration_blocked` are set, and coverage reads Partial.
fn build_packs(abc: &Abc, id: &AbcId, pass: PassToken, diags: &mut Vec<Diagnostic>) -> (Vec<PackRecord>, bool, bool) {
    let mut out = Vec::new();
    // Inspection-only preflight, before any `Ctx` exists: every `TraitData::Class` trait the
    // decompiler's own traversal reaches — script, instance and class trait vectors, and the
    // body traits of every method a body references — against both pool lengths (the parser
    // aligns instance and class counts, but the check does not lean on it). This is the one
    // reference `Ctx::new` and everything it feeds (pack enumeration, path resolution, pack
    // weights) dereference unguarded. A dangling method reference, by contrast, is guarded in
    // `AbcIndex`, so it damages but does not block; the per-reference checks below keep
    // reporting it for analyzable ABCs.
    if class_preflight(abc, id, diags) {
        return (out, true, true);
    }
    let mut damaged = false;
    for si in 0..abc.scripts.len() {
        let Some(s) = abc.scripts.get(si) else { continue };
        if s.init >= abc.methods.len() {
            damaged = true;
            diags.push(Diagnostic::new(Stage::Abc, DiagnosticKind::InitOutOfRange, Location::abc(id.input, id.tag_path.clone(), id.ordinal), format!("script {si} init method {} of {}", s.init, abc.methods.len())));
        }
        // The pack each script trait rides in, for the trait-level location; traits outside
        // every pack (a non-simple script's slot/const entries) are validated against the ABC
        // location instead. Every trait is validated exactly once, membership or not.
        let mut owner: Vec<Option<usize>> = vec![None; s.traits.len()];
        for (pi, p) in script::packs_for_abc(abc, si).into_iter().enumerate() {
            for &t in &p.traits {
                if let Some(o) = owner.get_mut(t) {
                    *o = Some(pi);
                }
            }
            out.push(PackRecord { id: PackId::new(id, si, pi, pass), pack: p, path: None });
        }
        for (t, tr) in s.traits.iter().enumerate() {
            if validate_trait(abc, tr, id, si, owner[t], t, diags) {
                damaged = true;
            }
        }
    }
    // Instance and class initializers and method traits also carry method pool references.
    let loc = || Location::abc(id.input, id.tag_path.clone(), id.ordinal);
    for (ii, i) in abc.instances.iter().enumerate() {
        if i.iinit >= abc.methods.len() {
            damaged = true;
            diags.push(Diagnostic::new(Stage::Abc, DiagnosticKind::InitOutOfRange, loc(), format!("instance {ii} iinit method {} of {}", i.iinit, abc.methods.len())));
        }
        for (t, tr) in i.traits.iter().enumerate() {
            if let Some(m) = tr.method() {
                if m >= abc.methods.len() {
                    damaged = true;
                    diags.push(Diagnostic::new(Stage::Trait, DiagnosticKind::MethodOutOfRange, loc(), format!("instance {ii} trait {t} references method {m} of {}", abc.methods.len())));
                }
            }
        }
    }
    for (ci, c) in abc.classes.iter().enumerate() {
        if c.cinit >= abc.methods.len() {
            damaged = true;
            diags.push(Diagnostic::new(Stage::Abc, DiagnosticKind::InitOutOfRange, loc(), format!("class {ci} cinit method {} of {}", c.cinit, abc.methods.len())));
        }
        for (t, tr) in c.traits.iter().enumerate() {
            if let Some(m) = tr.method() {
                if m >= abc.methods.len() {
                    damaged = true;
                    diags.push(Diagnostic::new(Stage::Trait, DiagnosticKind::MethodOutOfRange, loc(), format!("class {ci} trait {t} references method {m} of {}", abc.methods.len())));
                }
            }
        }
    }
    (out, damaged, false)
}

/// Cross-side deduplication mapping produced by [`InputView::collect_pair`].
pub(crate) struct PairRawDedup {
    pub unique_abcs: Vec<Option<Arc<Abc>>>,
    pub old_unique_of_ordinal: Vec<Option<usize>>,
    pub new_unique_of_ordinal: Vec<Option<usize>>,
}

struct ScannedAbcTag<'a> {
    tag_path: Vec<usize>,
    ordinal: u32,
    name: Option<String>,
    name_raw_range: Option<(usize, usize)>,
    raw_abc: Option<&'a [u8]>,
}

struct SwfScan<'a> {
    short_container: bool,
    diagnostics: Vec<Diagnostic>,
    untraversable_sprites: Vec<(Vec<usize>, [u8; 32])>,
    tags: Vec<ScannedAbcTag<'a>>,
}

#[derive(Clone)]
enum PendingLoc {
    Abc,
    Trait { script: usize, pack: usize, trait_idx: usize },
}

#[derive(Clone)]
struct PendingDiag {
    stage: Stage,
    kind: DiagnosticKind,
    loc: PendingLoc,
    message: String,
}

struct UniqueAbcParsed {
    abc: Option<Arc<Abc>>,
    notes: ParseNotes,
    parse_error: Option<String>,
    ref_damaged: bool,
    enumeration_blocked: bool,
    packs: Vec<(usize, usize, Pack)>,
    diags: Vec<PendingDiag>,
}

#[inline]
fn hash_128_bytes(bytes: &[u8]) -> u128 {
    use std::hash::Hasher;
    #[inline]
    fn splitmix64(mut x: u64) -> u64 {
        x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }
    let mut h1 = rustc_hash::FxHasher::default();
    let mut h2 = rustc_hash::FxHasher::default();
    h1.write_u64(0x243f_6a88_85a3_08d3);
    h2.write_u64(0x1319_8a2e_0370_7344);
    h1.write_usize(bytes.len());
    h1.write(bytes);
    h2.write_usize(bytes.len());
    h2.write(bytes);
    let a = splitmix64(h1.finish());
    let b = splitmix64(h2.finish() ^ a.rotate_left(31));
    ((a as u128) << 64) | (b as u128)
}

fn intern_raw_abc<'s>(
    data: &'s [u8],
    unique_payloads: &mut Vec<&'s [u8]>,
    by_hash: &mut FxHashMap<(u128, usize), Vec<usize>>,
) -> usize {
    let h = hash_128_bytes(data);
    let bucket = by_hash.entry((h, data.len())).or_default();
    for &idx in bucket.iter() {
        if unique_payloads[idx] == data {
            return idx;
        }
    }
    let idx = unique_payloads.len();
    unique_payloads.push(data);
    bucket.push(idx);
    idx
}

fn scan_swf_tags(id: InputId, swf: &Swf) -> SwfScan<'_> {
    let short_container = swf.warnings.iter().any(|w| {
        w.starts_with("zlib stream ended early")
            || w.starts_with("LZMA stream ended early")
            || w.starts_with("decompressed ")
            || w.starts_with("file is ")
    });
    let mut diagnostics = Vec::new();
    for w in &swf.warnings {
        diagnostics.push(Diagnostic::new(Stage::Input, DiagnosticKind::SwfWarning, Location::input(id), w.clone()));
    }
    if !swf.timeline.trailer.is_empty() {
        diagnostics.push(Diagnostic::new(
            Stage::Input,
            DiagnosticKind::TrailerBytes,
            Location::input(id),
            format!("{} trailing bytes after the root End tag", swf.timeline.trailer.len()),
        ));
    }
    let mut untraversable_sprites = Vec::new();
    let mut tags = Vec::new();
    swf.walk(|path, t| {
        if let Some(s) = &t.sprite {
            if !s.has_end {
                let msg = format!("sprite at {path:?} has no End tag");
                diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::SpriteUntraversable, Location::tag(id, path.to_vec()), msg));
            }
            if !s.trailer.is_empty() {
                let msg = format!("sprite at {path:?} holds {} bytes after its End tag", s.trailer.len());
                diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::TrailerBytes, Location::tag(id, path.to_vec()), msg));
            }
        } else if t.code == code::DEFINE_SPRITE {
            untraversable_sprites.push((path.to_vec(), Sha256::digest(&t.body).into()));
            let msg = if t.body.len() < 4 {
                format!("sprite at {path:?} body is {} bytes, too small for its id/frame-count header", t.body.len())
            } else {
                format!("sprite at {path:?} was not parsed (nesting depth limit)")
            };
            diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::SpriteUntraversable, Location::tag(id, path.to_vec()), msg));
        }
        if t.error.is_some() {
            let msg = format!("{} at 0x{:x}: {}", t.name(), t.offset, t.error.as_deref().unwrap_or_default());
            diagnostics.push(Diagnostic::new(Stage::Tag, DiagnosticKind::TagTruncated, Location::tag(id, path.to_vec()), msg));
        }
        if t.code != code::DO_ABC && t.code != code::DO_ABC2 {
            return;
        }
        let ordinal = tags.len() as u32;
        let (name, name_raw_range, raw_abc) = match tag_abc(t) {
            Some((data, name)) if t.code != code::DO_ABC2 || tag_name_range(t).is_some() => (name, tag_name_range(t), Some(data)),
            _ => (None, None, None),
        };
        tags.push(ScannedAbcTag {
            tag_path: path.to_vec(),
            ordinal,
            name,
            name_raw_range,
            raw_abc,
        });
    });
    SwfScan { short_container, diagnostics, untraversable_sprites, tags }
}

fn parse_and_validate_abc(data: &[u8]) -> UniqueAbcParsed {
    let (parsed, notes) = Abc::parse_with_notes(data);
    let abc = match parsed {
        Ok(a) => Arc::new(a),
        Err(e) => {
            return UniqueAbcParsed {
                abc: None,
                notes,
                parse_error: Some(e.to_string()),
                ref_damaged: false,
                enumeration_blocked: false,
                packs: Vec::new(),
                diags: Vec::new(),
            };
        }
    };
    let mut diags = Vec::new();
    let groups = abc.scripts.iter().enumerate().map(|(i, s)| ("script", i, &s.traits))
        .chain(abc.instances.iter().enumerate().map(|(i, s)| ("instance", i, &s.traits)))
        .chain(abc.classes.iter().enumerate().map(|(i, s)| ("class", i, &s.traits)))
        .chain(abc.bodies.iter().enumerate().map(|(i, b)| ("body", i, &b.traits)));
    for (owner, index, traits) in groups {
        for (t, tr) in traits.iter().enumerate() {
            if let TraitData::Class { class, .. } = tr.data {
                if class >= abc.instances.len() || class >= abc.classes.len() {
                    diags.push(PendingDiag {
                        stage: Stage::Trait,
                        kind: DiagnosticKind::ClassOutOfRange,
                        loc: PendingLoc::Abc,
                        message: format!("{owner} {index} trait {t} references class {class} of {} classes, {} instances", abc.classes.len(), abc.instances.len()),
                    });
                }
            }
        }
    }
    if !diags.is_empty() {
        return UniqueAbcParsed {
            abc: Some(abc),
            notes,
            parse_error: None,
            ref_damaged: true,
            enumeration_blocked: true,
            packs: Vec::new(),
            diags,
        };
    }

    let mut damaged = false;
    let mut packs = Vec::new();
    for si in 0..abc.scripts.len() {
        let Some(s) = abc.scripts.get(si) else { continue };
        if s.init >= abc.methods.len() {
            damaged = true;
            diags.push(PendingDiag {
                stage: Stage::Abc,
                kind: DiagnosticKind::InitOutOfRange,
                loc: PendingLoc::Abc,
                message: format!("script {si} init method {} of {}", s.init, abc.methods.len()),
            });
        }
        let mut owner: Vec<Option<usize>> = vec![None; s.traits.len()];
        for (pi, p) in script::packs_for_abc(&abc, si).into_iter().enumerate() {
            for &t in &p.traits {
                if let Some(o) = owner.get_mut(t) {
                    *o = Some(pi);
                }
            }
            packs.push((si, pi, p));
        }
        for (t, tr) in s.traits.iter().enumerate() {
            let loc = match owner[t] {
                Some(pi) => PendingLoc::Trait { script: si, pack: pi, trait_idx: t },
                None => PendingLoc::Abc,
            };
            if let Some(m) = tr.method() {
                if m >= abc.methods.len() {
                    damaged = true;
                    diags.push(PendingDiag {
                        stage: Stage::Trait,
                        kind: DiagnosticKind::MethodOutOfRange,
                        loc: loc.clone(),
                        message: format!("script {si} trait {t} references method {m} of {}", abc.methods.len()),
                    });
                }
            }
            if let TraitData::Class { class, .. } = &tr.data {
                if *class >= abc.classes.len() {
                    damaged = true;
                    diags.push(PendingDiag {
                        stage: Stage::Trait,
                        kind: DiagnosticKind::ClassOutOfRange,
                        loc,
                        message: format!("script {si} trait {t} references class {class} of {}", abc.classes.len()),
                    });
                }
            }
        }
    }
    for (ii, i) in abc.instances.iter().enumerate() {
        if i.iinit >= abc.methods.len() {
            damaged = true;
            diags.push(PendingDiag {
                stage: Stage::Abc,
                kind: DiagnosticKind::InitOutOfRange,
                loc: PendingLoc::Abc,
                message: format!("instance {ii} iinit method {} of {}", i.iinit, abc.methods.len()),
            });
        }
        for (t, tr) in i.traits.iter().enumerate() {
            if let Some(m) = tr.method() {
                if m >= abc.methods.len() {
                    damaged = true;
                    diags.push(PendingDiag {
                        stage: Stage::Trait,
                        kind: DiagnosticKind::MethodOutOfRange,
                        loc: PendingLoc::Abc,
                        message: format!("instance {ii} trait {t} references method {m} of {}", abc.methods.len()),
                    });
                }
            }
        }
    }
    for (ci, c) in abc.classes.iter().enumerate() {
        if c.cinit >= abc.methods.len() {
            damaged = true;
            diags.push(PendingDiag {
                stage: Stage::Abc,
                kind: DiagnosticKind::InitOutOfRange,
                loc: PendingLoc::Abc,
                message: format!("class {ci} cinit method {} of {}", c.cinit, abc.methods.len()),
            });
        }
        for (t, tr) in c.traits.iter().enumerate() {
            if let Some(m) = tr.method() {
                if m >= abc.methods.len() {
                    damaged = true;
                    diags.push(PendingDiag {
                        stage: Stage::Trait,
                        kind: DiagnosticKind::MethodOutOfRange,
                        loc: PendingLoc::Abc,
                        message: format!("class {ci} trait {t} references method {m} of {}", abc.methods.len()),
                    });
                }
            }
        }
    }
    UniqueAbcParsed {
        abc: Some(abc),
        notes,
        parse_error: None,
        ref_damaged: damaged,
        enumeration_blocked: false,
        packs,
        diags,
    }
}

fn materialize_view<'a>(
    id: InputId,
    swf: &'a Swf,
    scan: SwfScan<'a>,
    tag_unique: &[Option<usize>],
    unique_parsed: &[UniqueAbcParsed],
) -> InputView<'a> {
    let pass = PassToken::next_pass();
    let mut inv = InputView {
        id,
        key: String::new(),
        swf,
        pass,
        abcs: Vec::with_capacity(scan.tags.len()),
        parsed: ParsedStore::Shared(Vec::new()),
        diagnostics: scan.diagnostics,
        untraversable_sprites: scan.untraversable_sprites,
        short_container: scan.short_container,
    };
    for (tag, &u_idx) in scan.tags.into_iter().zip(tag_unique) {
        let abc_id = AbcId { input: id, tag_path: tag.tag_path.clone(), ordinal: tag.ordinal };
        let record = match u_idx {
            None => AbcRecord {
                id: abc_id,
                name: None,
                name_raw_range: None,
                parsed_slot: None,
                notes: ParseNotes::default(),
                parse_error: Some("DoABC2 flags/name header is not readable".into()),
                ref_damaged: false,
                enumeration_blocked: false,
                packs: Vec::new(),
            },
            Some(uid) => {
                let u = &unique_parsed[uid];
                let parsed_slot = u.abc.as_ref().map(|abc| {
                    let ParsedStore::Shared(vec) = &mut inv.parsed else {
                        unreachable!();
                    };
                    let slot = vec.len();
                    vec.push((tag.tag_path.clone(), Arc::clone(abc)));
                    slot
                });
                for d in &u.diags {
                    let loc = match d.loc {
                        PendingLoc::Abc => Location::abc(abc_id.input, abc_id.tag_path.clone(), abc_id.ordinal),
                        PendingLoc::Trait { script, pack, trait_idx } => {
                            Location::trait_at(abc_id.input, abc_id.tag_path.clone(), abc_id.ordinal, script, pack, trait_idx, None)
                        }
                    };
                    inv.diagnostics.push(Diagnostic::new(d.stage, d.kind, loc, d.message.clone()));
                }
                let packs = u
                    .packs
                    .iter()
                    .map(|(si, pi, p)| PackRecord {
                        id: PackId::new(&abc_id, *si, *pi, pass),
                        pack: p.clone(),
                        path: None,
                    })
                    .collect();
                AbcRecord {
                    id: abc_id,
                    name: tag.name,
                    name_raw_range: tag.name_raw_range,
                    parsed_slot,
                    notes: u.notes.clone(),
                    parse_error: u.parse_error.clone(),
                    ref_damaged: u.ref_damaged,
                    enumeration_blocked: u.enumeration_blocked,
                    packs,
                }
            }
        };
        inv.push_record_diagnostics(&record);
        inv.abcs.push(record);
    }
    inv
}

/// The inspection preflight: scans every trait vector the `Ctx::new` traversal can reach for
/// a `TraitData::Class` reference outside `0..classes.len()` (both pool lengths checked
/// explicitly), reporting one diagnostic per dangling reference. Returns whether any was
/// found; on `true` the caller must not build a `Ctx` for this ABC.
fn class_preflight(abc: &Abc, id: &AbcId, diags: &mut Vec<Diagnostic>) -> bool {
    let loc = || Location::abc(id.input, id.tag_path.clone(), id.ordinal);
    let groups = abc.scripts.iter().enumerate().map(|(i, s)| ("script", i, &s.traits))
        .chain(abc.instances.iter().enumerate().map(|(i, s)| ("instance", i, &s.traits)))
        .chain(abc.classes.iter().enumerate().map(|(i, s)| ("class", i, &s.traits)))
        .chain(abc.bodies.iter().enumerate().map(|(i, b)| ("body", i, &b.traits)));
    let before = diags.len();
    for (owner, index, traits) in groups {
        for (t, tr) in traits.iter().enumerate() {
            if let TraitData::Class { class, .. } = tr.data {
                if class >= abc.instances.len() || class >= abc.classes.len() {
                    diags.push(Diagnostic::new(Stage::Trait, DiagnosticKind::ClassOutOfRange, loc(), format!("{owner} {index} trait {t} references class {class} of {} classes, {} instances", abc.classes.len(), abc.instances.len())));
                }
            }
        }
    }
    diags.len() != before
}

/// A script trait's references, located by its pack when it rides in one and by its ABC
/// otherwise. Returns whether any reference was out of range.
fn validate_trait(abc: &Abc, tr: &Trait, id: &AbcId, script: usize, pack: Option<usize>, t: usize, diags: &mut Vec<Diagnostic>) -> bool {
    match pack {
        Some(pi) => validate_trait_ref(abc, tr, Location::trait_at(id.input, id.tag_path.clone(), id.ordinal, script, pi, t, None), || format!("script {script} trait {t}"), diags),
        None => validate_trait_ref(abc, tr, Location::abc(id.input, id.tag_path.clone(), id.ordinal), || format!("script {script} trait {t}"), diags),
    }
}

/// The raw reference checks one trait gets, wherever it lives: its method reference against
/// the method pool and, for a class trait, the class reference against the class pool.
/// Returns whether either was out of range; `describe` renders the trait's owner prefix for
/// the message.
fn validate_trait_ref(abc: &Abc, tr: &Trait, loc: Location, describe: impl Fn() -> String, diags: &mut Vec<Diagnostic>) -> bool {
    let mut damaged = false;
    if let Some(m) = tr.method() {
        if m >= abc.methods.len() {
            damaged = true;
            diags.push(Diagnostic::new(Stage::Trait, DiagnosticKind::MethodOutOfRange, loc.clone(), format!("{} references method {m} of {}", describe(), abc.methods.len())));
        }
    }
    if let TraitData::Class { class, .. } = &tr.data {
        if *class >= abc.classes.len() {
            damaged = true;
            diags.push(Diagnostic::new(Stage::Trait, DiagnosticKind::ClassOutOfRange, loc, format!("{} references class {class} of {}", describe(), abc.classes.len())));
        }
    }
    damaged
}

/// Which packs a driver plans to inspect. `Only` accepts IDs from the current planning pass.
/// Save raw coordinates separately if you need to select the same locations in a later pass.
/// Equality compares the listed locations, following [`PackId`] equality.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Selection {
    /// Every pack.
    All,
    /// No pack.
    #[default]
    None,
    /// Exactly the packs whose ids are listed.
    Only(Vec<PackId>),
}

impl Selection {
    pub fn only(ids: impl IntoIterator<Item = PackId>) -> Selection {
        Selection::Only(ids.into_iter().collect())
    }

    /// Whether the selection includes this pack. `Only` checks both location and pass.
    pub fn contains(&self, id: &PackId) -> bool {
        match self {
            Selection::All => true,
            Selection::None => false,
            Selection::Only(v) => v.iter().any(|p| p.same_location(id) && p.pass() == id.pass()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::Rect;

    /// A minimal valid ABC: one string ("A"), one package namespace over it, one QName over
    /// both, one method, and — when `scripts` says so — one script with one public slot trait.
    fn test_abc(with_script: bool) -> Vec<u8> {
        let mut d = Vec::new();
        d.extend_from_slice(&16u16.to_le_bytes()); // minor
        d.extend_from_slice(&46u16.to_le_bytes()); // major
        d.push(1); // int pool
        d.push(1); // uint pool
        d.push(2); // double pool: implicit 0 + one 8-byte double
        d.extend_from_slice(&[0; 8]);
        d.push(2); // string pool: implicit "" + one entry "A" (count includes the implicit entry)
        d.push(1);
        d.push(b'A');
        d.push(2); // namespace pool: implicit, PACKAGE("A")
        d.push(0x16);
        d.push(1);
        d.push(1); // ns_set pool
        d.push(2); // multiname pool: implicit, QName(ns 1, name 1)
        d.push(0x07);
        d.push(1);
        d.push(1);
        d.push(1); // method count
        d.extend_from_slice(&[0, 0, 0, 0]); // params, return, name, flags
        d.push(0); // metadata
        d.push(0); // instances (the class count is the same, no byte of its own)
        if with_script {
            d.push(1); // script count
            d.extend_from_slice(&[0, 1, 1, 0x00, 0, 0, 0]); // init 0, one slot trait named QName 1
        } else {
            d.push(0); // script count
        }
        d.push(0); // body count
        d
    }

    fn do_abc(abc: &[u8]) -> Tag {
        Tag::new(code::DO_ABC, abc.to_vec())
    }

    fn do_abc2(flags: u32, name: &str, abc: &[u8]) -> Tag {
        let mut body = flags.to_le_bytes().to_vec();
        body.extend_from_slice(name.as_bytes());
        body.push(0);
        body.extend_from_slice(abc);
        Tag::new(code::DO_ABC2, body)
    }

    fn swf_with(mut tags: Vec<Tag>) -> Swf {
        // The End tag makes `Swf::new` mark the timeline as intact, which the manifest
        // completeness checks observe.
        tags.push(Tag::new(code::END, Vec::new()));
        Swf::new(30, Rect { x_min: 0, x_max: 0, y_min: 0, y_max: 0 }, 24.0, 1, tags)
    }

    #[test]
    fn keeps_bad_payload_tags_raw() {
        // A DoABC whose body is not an ABC at all, and a DoABC2 whose header cannot be walked:
        // both stay in the inventory as raw bytes with a parse diagnostic, zero packs.
        let swf = swf_with(vec![do_abc(&[0xff, 0xff, 0xff]), Tag::new(code::DO_ABC2, vec![1, 2])]);
        let inv = InputView::build("bad", &swf);
        let abcs: Vec<AbcView> = inv.abcs().collect();
        assert_eq!(abcs.len(), 2);
        assert_eq!(abcs[0].tag_code(), code::DO_ABC);
        assert_eq!(abcs[0].raw_abc().unwrap(), &[0xff, 0xff, 0xff]);
        assert_eq!(abcs[0].raw_tag(), &[0xff, 0xff, 0xff]);
        assert!(abcs[0].abc().is_none());
        assert!(abcs[0].parse_error().is_some());
        assert_eq!(abcs[0].pack_count(), 0);
        assert_eq!(abcs[0].coverage(), Coverage::Partial);
        assert_eq!(abcs[1].tag_code(), code::DO_ABC2);
        assert_eq!(abcs[1].flags(), None);
        assert_eq!(abcs[1].raw_tag(), &[1, 2]);
        assert!(abcs[1].raw_abc().is_none());
        assert_eq!(abcs[1].pack_count(), 0);
        assert!(inv.diagnostics().iter().any(|d| d.kind == DiagnosticKind::AbcParseFailed));
        // A bad payload degrades the input's manifest completeness, not its contents.
        assert_eq!(inv.coverage(), Coverage::Partial);
    }

    #[test]
    fn enumerates_packs_and_raw_trait_info() {
        let abc = test_abc(true);
        let swf = swf_with(vec![do_abc2(1, "Main", &abc)]);
        let inv = InputView::build("one", &swf);
        assert_eq!(inv.coverage(), Coverage::Complete);
        let views: Vec<PackView> = inv.packs().collect();
        assert_eq!(views.len(), 1);
        let p = &views[0];
        assert_eq!(p.abc_id().tag_path, vec![0]);
        assert_eq!(p.pack().script, 0);
        assert_eq!(p.pack().traits, vec![0]);
        assert_eq!(p.pack().traits, vec![0]);
        assert!(p.pack().is_simple);
        assert!(p.path().is_none(), "no path before the planning safety proof");
        // Raw script and trait info, straight from the parsed model.
        assert_eq!(p.script_info().init, 0);
        let abc_ref = p.abc();
        assert_eq!(abc_ref.methods.len(), 1);
        assert_eq!(abc_ref.bodies.len(), 0);
        let tr = &p.script_info().traits[0];
        assert_eq!(tr.name, 1);
        assert_eq!(tr.kind(), 0x00); // slot
        assert_eq!(tr.attrs, 0);
        assert_eq!(abc_ref.local_name(tr.name), "A");
        assert_eq!(abc_ref.package_of(tr.name), "A");
    }

    #[test]
    fn zero_scripts_yield_zero_packs_but_stay_listed() {
        let swf = swf_with(vec![do_abc(&test_abc(false))]);
        let inv = InputView::build("empty", &swf);
        assert_eq!(inv.abcs().count(), 1);
        assert_eq!(inv.packs().count(), 0);
        assert!(inv.diagnostics().iter().any(|d| d.kind == DiagnosticKind::ZeroPacks));
        // A clean ABC with no scripts is still a complete manifest.
        assert_eq!(inv.coverage(), Coverage::Complete);
        assert_eq!(inv.abcs().count(), 1);
        assert_eq!(inv.packs().count(), 0);
    }

    #[test]
    fn flags_and_names_of_doabc2() {
        let swf = swf_with(vec![do_abc2(1, "Main", &test_abc(false))]);
        let inv = InputView::build("flags", &swf);
        let a = inv.abcs().next().unwrap();
        assert_eq!(a.flags(), Some(1));
        assert_eq!(a.name(), Some("Main"));
        // DoABC has neither.
        let swf = swf_with(vec![do_abc(&test_abc(false))]);
        let inv = InputView::build("noflags", &swf);
        let a = inv.abcs().next().unwrap();
        assert_eq!(a.flags(), None);
        assert_eq!(a.name(), None);
    }

    #[test]
    fn surfaces_duplicate_and_out_of_range_bodies() {
        // One method, three bodies: two for method 0 (duplicate) and one for method 9 (out of
        // range). The parse keeps the last body for method 0, silently; the inventory reports
        // all of it.
        let mut abc = test_abc(false);
        let n = abc.len() - 1; // overwrite the trailing body count
        abc[n] = 3;
        for method in [0u8, 0, 9] {
            abc.extend_from_slice(&[method, 1, 1, 1, 1, 0, 0, 0]); // stack/regs/scopes/len 0, exc 0, traits 0
        }
        let swf = swf_with(vec![do_abc(&abc)]);
        let inv = InputView::build("bodies", &swf);
        let kinds: Vec<DiagnosticKind> = inv.diagnostics().iter().map(|d| d.kind).collect();
        assert!(kinds.contains(&DiagnosticKind::DuplicateMethodBody));
        assert!(kinds.contains(&DiagnosticKind::MethodOutOfRange));
        // The body-level diagnostics pin the body and method index.
        let oob = inv.diagnostics().iter().find(|d| d.kind == DiagnosticKind::MethodOutOfRange).unwrap();
        assert!(matches!(oob.location, Location::Body { method: 9, body: Some(2), .. }));
        // Out-of-range and duplicate references are recorded, but they also make the input's
        // structural coverage partial: absence of evidence here is not trustworthy.
        assert_eq!(inv.coverage(), Coverage::Partial);
    }

    #[test]
    fn truncated_body_marks_coverage_partial() {
        // A perfectly formed DoABC tag whose ABC's body section is cut off: the tag itself is
        // intact, but the parse stopped early — coverage must say so.
        let mut abc = test_abc(false);
        let n = abc.len() - 1; // replace the declared body count
        abc[n] = 1;
        abc.extend_from_slice(&[0, 1, 1, 1, 1, 0xff, 0x7f]);
        let swf = swf_with(vec![do_abc(&abc)]);
        let inv = InputView::build("cut-body", &swf);
        let a = inv.abcs().next().unwrap();
        assert!(!a.tag_truncated(), "the tag itself is intact");
        assert!(a.abc().is_some(), "the ABC still parses");
        assert_eq!(a.coverage(), Coverage::Partial);
        assert_eq!(inv.coverage(), Coverage::Partial);
    }

    #[test]
    fn pack_locations_survive_passes_but_selections_check_provenance() {
        let swf = swf_with(vec![do_abc(&test_abc(true))]);
        let inv1 = InputView::with_input_id(InputId(7), "a", &swf);
        let mut inv2 = InputView::with_input_id(InputId(7), "a", &swf);
        let id1 = inv1.packs().next().unwrap().id();
        let id2 = inv2.packs().next().unwrap().id();
        let p1 = inv1.pack_view(&id1).unwrap();
        let p2 = inv2.pack_view(&id2).unwrap();
        // Two passes over the same pack: same location, different pass, equal ids.
        assert!(p1.id().same_location(&p2.id()));
        assert_ne!(p1.id().pass(), p2.id().pass());
        assert_eq!(p1.id(), p2.id());
        assert!(!p1.id().crosses_input(&p2.id()));
        // Different inputs cross.
        let inv3 = InputView::with_input_id(InputId(8), "b", &swf);
        let p3 = inv3.pack_view(&inv3.packs().next().unwrap().id()).unwrap();
        assert!(p1.id().crosses_input(&p3.id()));
        // Same-location IDs can compare equal across passes. Selection requires provenance.
        let sel = Selection::only([id1]);
        assert!(sel.contains(&id1));
        assert!(!sel.contains(&id2));
        assert!(Selection::only([id2]).contains(&id2));
        assert!(Selection::All.contains(&p3.id()));
        assert!(!Selection::None.contains(&id1));
        // Planning attaches the path through either pass's id.
        assert!(inv2.set_pack_path(&id1, "com/A.as"));
        assert_eq!(inv2.pack_view(&id2).unwrap().path(), Some("com/A.as"));
        assert!(!inv2.set_pack_path(&p3.id(), "x")); // p3 belongs to another input
    }

    #[test]
    fn inventory_collects_deterministically() {
        let swf = swf_with(vec![do_abc(&test_abc(true)), do_abc(&[0xff, 0xff, 0xff])]);
        let inv = InputView::with_input_id(InputId(0), "in", &swf);
        // Rebuilding the same input twice yields identical diagnostics: collection is a pure
        // function of the SWF (only the pass token differs, and no id carries it).
        let inv2 = InputView::with_input_id(InputId(0), "in", &swf);
        assert_eq!(inv.diagnostics(), inv2.diagnostics());
        assert_eq!(inv.identity().id, InputId(0));
        assert_eq!(inv.identity().key, "in");
        assert_eq!(inv.abcs().count(), 2);
        let views: Vec<AbcView> = inv.abcs().collect();
        assert_eq!(views[0].tag_code(), code::DO_ABC);
        assert!(views[1].abc().is_none());
        assert_eq!(views[0].coverage(), Coverage::Complete);
        assert_eq!(views[1].coverage(), Coverage::Partial);
        assert_eq!(inv.packs().count(), 1);
        // The failed tag's diagnostic is present.
        assert!(inv.diagnostics().iter().any(|d| d.kind == DiagnosticKind::AbcParseFailed));
        assert_eq!(inv.coverage(), Coverage::Partial);
    }

    #[test]
    fn completeness_from_swf_truncation() {
        // A SWF whose tag stream was cut: the truncated tag carries an error, and the
        // inventory reflects it in coverage and a TagTruncated diagnostic.
        let mut tags = vec![do_abc(&test_abc(true))];
        let mut cut = do_abc(&test_abc(false));
        cut.declared_len = Some(999);
        cut.error = Some("tag truncated: declared 999 bytes".into());
        tags.push(cut);
        let swf = swf_with(tags);
        let inv = InputView::build("cut", &swf);
        assert_eq!(inv.coverage(), Coverage::Partial);
        assert!(inv.diagnostics().iter().any(|d| d.kind == DiagnosticKind::TagTruncated));
    }

    /// A DoABC2 whose name is not NUL-terminated (the tag stream cut the tag short after the
    /// name): the name never terminates inside the tag, so no offset after it can be trusted.
    #[test]
    fn unterminated_doabc2_name_keeps_raw_evidence() {
        let mut body = 1u32.to_le_bytes().to_vec();
        body.extend_from_slice(b"Main"); // no NUL, nothing after
        let mut tag = Tag::new(code::DO_ABC2, body);
        tag.declared_len = Some(999);
        tag.error = Some("tag truncated: declared 999 bytes".into());
        let swf = swf_with(vec![tag]);
        let inv = InputView::build("eof-name", &swf);
        let a = inv.abcs().next().unwrap();
        assert_eq!(a.tag_code(), code::DO_ABC2);
        assert_eq!(a.flags(), Some(1), "the flags word itself is still readable");
        assert_eq!(a.name(), None);
        assert_eq!(a.name_raw_range(), None);
        assert!(a.raw_abc().is_none(), "no ABC offset is derivable");
        assert_eq!(a.raw_tag(), &{
            let mut b = 1u32.to_le_bytes().to_vec();
            b.extend_from_slice(b"Main");
            b
        });
        assert!(a.abc().is_none());
        assert!(a.parse_error().is_some());
        assert_eq!(a.coverage(), Coverage::Partial);
        assert!(inv.diagnostics().iter().any(|d| d.kind == DiagnosticKind::TagTruncated));
        assert_eq!(inv.coverage(), Coverage::Partial);
        assert!(!a.absence_trustworthy(), "tag cut off: absence of diagnostics means nothing");
    }

    /// A lossy DoABC2 name: the lossy string and the exact original bytes are both exposed.
    #[test]
    fn lossy_doabc2_name_keeps_raw_range() {
        let mut body = 0u32.to_le_bytes().to_vec();
        body.extend_from_slice(&[0xff, 0xfe]); // not valid UTF-8
        body.push(0);
        body.extend_from_slice(&test_abc(false));
        let swf = swf_with(vec![Tag::new(code::DO_ABC2, body)]);
        let inv = InputView::build("lossy-name", &swf);
        let a = inv.abcs().next().unwrap();
        assert_eq!(a.name(), Some("\u{fffd}\u{fffd}"));
        assert_eq!(a.name_raw_range(), Some((4, 2)));
        let (s, l) = a.name_raw_range().unwrap();
        assert_eq!(&a.raw_tag()[s..s + l], &[0xff, 0xfe]);
        assert_eq!(a.coverage(), Coverage::Complete, "lossy text is evidence, not damage");
        assert_eq!(inv.coverage(), Coverage::Complete);
        // An ASCII name records the same range and decodes identically.
        let swf = swf_with(vec![do_abc2(0, "Main", &test_abc(false))]);
        let inv = InputView::build("ascii-name", &swf);
        let a = inv.abcs().next().unwrap();
        assert_eq!(a.name_raw_range(), Some((4, 4)));
        assert_eq!(a.name(), Some("Main"));
    }

    /// The per-tag ParseNotes are exposed: lossy constant-pool strings with their exact byte
    /// ranges, and trailing bytes. Lossy strings are evidence, not damage.
    #[test]
    fn parse_notes_and_lossy_strings_exposed() {
        // One string of two bytes that are not valid UTF-8 (pool index 2).
        let mut abc = Vec::new();
        abc.extend_from_slice(&16u16.to_le_bytes());
        abc.extend_from_slice(&46u16.to_le_bytes());
        abc.push(1); // ints
        abc.push(1); // uints
        abc.push(2); // doubles
        abc.extend_from_slice(&[0; 8]);
        abc.push(3); // strings: implicit 0, "", [ff fe] (count includes the implicit entry)
        abc.push(0);
        abc.push(2); // U30 length of the lossy string's bytes
        let off = abc.len();
        abc.extend_from_slice(&[0xff, 0xfe]);
        abc.push(1); // namespaces
        abc.push(1); // ns_sets
        abc.push(1); // multinames
        abc.push(1); // method count
        abc.extend_from_slice(&[0, 0, 0, 0]);
        abc.push(0); // metadata
        abc.push(0); // instances
        abc.push(0); // scripts
        abc.push(0); // bodies
        abc.extend_from_slice(&[0xde, 0xad]); // trailing garbage
        let swf = swf_with(vec![do_abc(&abc)]);
        let inv = InputView::build("notes", &swf);
        let a = inv.abcs().next().unwrap();
        assert!(a.abc().is_some());
        assert_eq!(a.notes().lossy_strings, vec![(2, off, 2)]);
        assert_eq!(&a.raw_abc().unwrap()[off..off + 2], &[0xff, 0xfe]);
        assert_eq!(a.notes().trailing_bytes, 2);
        assert_eq!(a.notes().version, (16, 46));
        assert_eq!(a.coverage(), Coverage::Complete);
        assert!(a.absence_trustworthy(), "lossy text and trailing bytes do not untrust the parse");
    }

    /// A short container or a short decompression: the bytes behind the declared size never
    /// existed, so even a cleanly parsed ABC's "no diagnostics" means nothing — the tag and
    /// the input coverage say Partial, and absence is not trustworthy.
    #[test]
    fn short_container_untrusts_complete_tags() {
        let mut swf = swf_with(vec![do_abc2(1, "Main", &test_abc(true))]);
        swf.warnings.push("decompressed 100 of 200 bytes".into());
        let inv = InputView::build("short", &swf);
        let a = inv.abcs().next().unwrap();
        assert!(a.abc().is_some(), "the tag itself parses cleanly");
        assert!(!a.tag_truncated());
        assert_eq!(a.coverage(), Coverage::Partial, "the container is short: the manifest is not complete");
        assert!(!a.absence_trustworthy());
        assert_eq!(inv.coverage(), Coverage::Partial);
        // A short uncompressed file says the same thing.
        let mut swf = swf_with(vec![do_abc(&test_abc(true))]);
        swf.warnings.push("file is 40 bytes shorter than its header says".into());
        let inv = InputView::build("short-plain", &swf);
        assert_eq!(inv.coverage(), Coverage::Partial);
        assert!(!inv.abcs().next().unwrap().absence_trustworthy());
        // An unrelated warning (e.g. a missing End tag, mirrored into warnings) does not
        // untrust a clean tag by itself; here the End tag exists, so the warning is foreign.
        let mut swf = swf_with(vec![do_abc(&test_abc(true))]);
        swf.warnings.push("unrelated note".into());
        let inv = InputView::build("foreign-warning", &swf);
        assert_eq!(inv.abcs().next().unwrap().coverage(), Coverage::Complete);
        assert!(inv.abcs().next().unwrap().absence_trustworthy());
    }

    /// A nested DefineSprite whose child timeline the reader could not traverse: no End tag,
    /// or a body too small for its header. The manifest says Partial and the condition is
    /// reported at the sprite's own tag path. The fixtures go through the real reader
    /// (`Swf::save` + `Swf::parse`): only `Swf::parse` builds a DefineSprite's child
    /// timeline, so a hand-built `Swf` cannot stand in for it.
    #[test]
    fn untraversable_sprites_report_and_degrade_coverage() {
        use crate::io::Writer;
        let parsed = |tags: Vec<Tag>| -> Swf {
            let swf = swf_with(tags);
            Swf::parse(&swf.save(&crate::swf::SaveOptions { compression: crate::container::Compression::None, encrypt: false }).unwrap()).unwrap()
        };
        let sprite = |children: Vec<u8>| {
            let mut body = Vec::new();
            body.extend_from_slice(&7u16.to_le_bytes()); // character id
            body.extend_from_slice(&1u16.to_le_bytes()); // frame count
            body.extend_from_slice(&children);
            Tag::new(code::DEFINE_SPRITE, body)
        };
        // Sprite without an End tag among its children.
        let mut w = Writer::new();
        do_abc(&test_abc(true)).write(&mut w);
        let swf = parsed(vec![sprite(w.data)]);
        let inv = InputView::build("sprite-noend", &swf);
        assert_eq!(inv.coverage(), Coverage::Partial, "the sprite timeline never reached an End tag");
        assert!(inv.diagnostics().iter().any(|d| d.kind == DiagnosticKind::SpriteUntraversable));

        // A sprite body too small for the 4-byte id/frame-count header: no timeline at all.
        let swf = parsed(vec![Tag::new(code::DEFINE_SPRITE, vec![1, 2])]);
        let inv = InputView::build("sprite-tiny", &swf);
        assert_eq!(inv.coverage(), Coverage::Partial);
        let d = inv.diagnostics().iter().find(|d| d.kind == DiagnosticKind::SpriteUntraversable).unwrap();
        assert!(d.message.contains("too small"), "the message names the missing header: {}", d.message);

        // The good case: a complete sprite keeps the input Complete.
        let mut w = Writer::new();
        do_abc(&test_abc(false)).write(&mut w);
        Tag::new(code::END, Vec::new()).write(&mut w);
        let swf = parsed(vec![sprite(w.data)]);
        let inv = InputView::build("sprite-ok", &swf);
        assert_eq!(inv.coverage(), Coverage::Complete);
        assert!(!inv.diagnostics().iter().any(|d| d.kind == DiagnosticKind::SpriteUntraversable));
    }

    /// An out-of-range instance iinit (the type index dereferences it unguarded, panicking
    /// the plan phase): reported and marked as reference damage.
    #[test]
    fn out_of_range_iinit_reported_and_marks_damage() {
        // One instance (name 1, super 0, no flags, no interfaces, iinit 9 of 1 method, no
        // traits) — the class count equals the instance count, so one class record follows
        // (cinit 0, no traits).
        let mut abc = test_abc(false);
        let tail = abc.split_off(abc.len() - 3); // instances count, scripts count, bodies count
        abc.push(1); // instance count
        abc.extend_from_slice(&[1, 0, 0, 0, 9, 0]); // instance record
        abc.extend_from_slice(&[0, 0]); // class record: cinit 0, no traits
        abc.extend_from_slice(&tail[1..]); // scripts 0, bodies 0
        let swf = swf_with(vec![do_abc(&abc)]);
        let inv = InputView::build("iinit", &swf);
        let d = inv.diagnostics().iter().find(|d| d.kind == DiagnosticKind::InitOutOfRange).unwrap();
        assert!(d.message.contains("instance 0 iinit method 9 of 1"), "{}", d.message);
        assert_eq!(inv.abcs().next().unwrap().coverage(), Coverage::Partial);
        assert!(!inv.abcs().next().unwrap().absence_trustworthy());
        assert_eq!(inv.coverage(), Coverage::Partial);
    }

    /// A dangling method reference on an instance trait (outside any pack — packs only
    /// enumerate script traits): validated independently of pack membership, marking the
    /// record damaged, since the type index dereferences it unguarded.
    #[test]
    fn out_of_range_instance_trait_method_reported() {
        // One instance (name 1, super 0, no flags, no interfaces, iinit 0) carrying one
        // method trait (name 1, disp 0) whose method is 9 of 1; the class count equals the
        // instance count, so one class record follows (cinit 0, no traits).
        let mut abc = test_abc(false);
        let tail = abc.split_off(abc.len() - 3); // instances count, scripts count, bodies count
        abc.push(1); // instance count
        abc.extend_from_slice(&[1, 0, 0, 0, 0, 1]); // instance record head + trait count
        abc.extend_from_slice(&[1, 0x01, 0, 9]); // trait: name 1, kind method, disp 0, method 9
        abc.extend_from_slice(&[0, 0]); // class record: cinit 0, no traits
        abc.extend_from_slice(&tail[1..]); // scripts 0, bodies 0
        let swf = swf_with(vec![do_abc(&abc)]);
        let inv = InputView::build("instance-trait", &swf);
        let d = inv.diagnostics().iter().find(|d| d.kind == DiagnosticKind::MethodOutOfRange).unwrap();
        assert!(d.message.contains("instance 0 trait 0 references method 9 of 1"), "{}", d.message);
        assert_eq!(d.stage, Stage::Trait);
        let a = inv.abcs().next().unwrap();
        assert_eq!(a.coverage(), Coverage::Partial, "a dangling instance method is damage even though no pack carries the trait");
        assert!(!a.absence_trustworthy());
        assert_eq!(inv.coverage(), Coverage::Partial);
        // The ABC still parses and packs still enumerate; the damage is reference-level.
        assert!(a.abc().is_some());
        assert_eq!(a.pack_count(), 0, "the script count is zero, so no pack rides on the damaged trait");
    }

    /// The parsed ABCs keep their addresses from planning to `into_parsed_abc_tags`: the AST
    /// index is keyed by `&Abc as *const Abc`, and a per-ABC move out of the records would
    /// dangle every key.
    #[test]
    fn parsed_abc_addresses_survive_into_parsed_abc_tags() {
        let swf = swf_with(vec![do_abc(&test_abc(true)), do_abc(&test_abc(false))]);
        let inv = InputView::with_input_id(InputId(0), "addr", &swf);
        // What planning would see: the address of each parsed ABC, by ordinal.
        let mut planned: Vec<(u32, usize)> = Vec::new();
        for v in inv.abcs() {
            if let Some(a) = v.abc() {
                planned.push((v.id().ordinal, a as *const Abc as usize));
            }
        }
        assert_eq!(planned.len(), 2);
        let (abcs, _) = inv.into_parsed_abc_tags();
        assert_eq!(abcs.len(), 2);
        for (slot, (ordinal, addr)) in planned.iter().enumerate() {
            let a = &abcs[slot].1;
            assert_eq!(a as *const Abc as usize, *addr, "the ABC of ordinal {ordinal} moved during the handover");
            assert_eq!(abcs[slot].0, vec![slot], "the tag path of ordinal {ordinal} travels with it");
        }
        // The raw ordinals stay distinct from the parsed slots: an unparsable tag shifts the
        // parsed numbering, never the ordinals.
        let swf = swf_with(vec![do_abc(&[0xff, 0xff, 0xff]), do_abc(&test_abc(true))]);
        let inv = InputView::with_input_id(InputId(0), "ord", &swf);
        let views: Vec<AbcView> = inv.abcs().collect();
        assert_eq!(views[0].id().ordinal, 0);
        assert!(views[0].abc().is_none());
        assert_eq!(views[1].id().ordinal, 1);
        assert!(views[1].abc().is_some());
        let (abcs, _) = inv.into_parsed_abc_tags();
        assert_eq!(abcs.len(), 1);
        assert_eq!(abcs[0].0, vec![1], "the parsed slot's tag path is the second tag's");
    }
}
