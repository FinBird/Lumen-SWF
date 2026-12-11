//! AS1/2 script indexing.
//!
//! AS1/2 actions live in timeline and sprite tags rather than in an ABC pool, so the index
//! walks those tag payloads and groups the resulting action blocks by their export path.

use super::*;
use crate::action::scripts::{self, Kind, Source};
use crate::diff::pcode_norm::CanonEncoder;

pub(in crate::diff) struct As2Entry {
    pub source: Source,
    pub digest: [u8; 32],
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::diff) struct As2Key {
    character: String,
    pub kind: Kind,
    frame: usize,
    depth: u16,
    header: String,
    duplicate: usize,
}

impl As2Key {
    pub fn display(&self) -> String {
        let prefix = if self.character.is_empty() {
            String::new()
        } else {
            format!("{}/", self.character)
        };
        let mut name = match self.kind {
            Kind::DoAction => format!("{prefix}frame_{}/DoAction", self.frame),
            Kind::DoInitAction => format!("{prefix}DoInitAction"),
            Kind::Button => format!("{prefix}Button"),
            Kind::ButtonCond => format!("{prefix}{}", self.header),
            Kind::ClipAction => format!("{prefix}frame_{}/ClipAction@{}/{}", self.frame, self.depth, self.header),
        };
        if self.duplicate > 0 {
            name.push_str(&format!(" #{}", self.duplicate + 1));
        }
        name
    }
}

pub(in crate::diff) fn as2_index(
    swf: &Swf,
    side: Side,
    id_map: &IdMap,
    deobfuscate: bool,
    show_non_semantic: bool,
) -> BTreeMap<As2Key, As2Entry> {
    use crate::tags::code::*;

    let names = Names::new(swf);
    let character = |tag: &Tag, fallback: &str| {
        let id = tag.character_id().unwrap_or(0);
        if let Some(exported) = names.export.get(&id).filter(|s| !s.is_empty()) {
            return exported.clone();
        }
        if !show_non_semantic && id != 0 {
            if let Some(CanonicalId(cid)) = id_map.get(side, id) {
                return format!("{fallback}_canon_{cid}");
            }
        }
        format!("{fallback}_{id}")
    };
    let mut entries = BTreeMap::new();
    let mut current = BTreeMap::new();
    let version = swf.header.version;
    let mut canonical = Vec::new();
    swf.walk(|path, tag| {
        let parent = &path[..path.len() - 1];
        let frame = current.entry(parent.to_vec()).or_insert(1usize);
        let mut add = |kind, index, start, end, header: Option<String>, depth| {
            let (character, frame) = match kind {
                Kind::DoInitAction => (character(tag, "sprite"), 0),
                Kind::Button | Kind::ButtonCond => (character(tag, &tag.name()), 0),
                _ => (swf.tag(parent).map_or_else(String::new, |t| character(t, &t.name())), *frame),
            };
            let mut key = As2Key {
                character,
                kind,
                frame,
                depth,
                header: header.clone().unwrap_or_default(),
                duplicate: 0,
            };
            while entries.contains_key(&key) {
                key.duplicate += 1;
            }
            let name = match kind {
                Kind::DoAction => "DoAction",
                Kind::DoInitAction => "DoInitAction",
                Kind::Button | Kind::ButtonCond => "Button",
                Kind::ClipAction => "ClipAction",
            };
            let source = Source {
                tag: path.to_vec(),
                kind,
                index,
                start,
                end,
                label: name.into(),
                export_name: name.into(),
                header,
            };
            canonical.clear();
            let mut out = CanonEncoder::new(&mut canonical, 5);
            out.byte(version);
            if deobfuscate {
                out.bytes(&source.actions_with(swf, true).to_bytes());
            } else {
                out.bytes(tag.body.get(start..end).unwrap_or(&[]));
            }
            entries.insert(
                key,
                As2Entry {
                    source,
                    digest: crate::digest::content(&canonical),
                },
            );
        };
        match tag.code {
            SHOW_FRAME => *frame += 1,
            DO_ACTION => add(Kind::DoAction, 0, 0, tag.body.len(), None, 0),
            DO_INIT_ACTION => add(Kind::DoInitAction, 0, 2.min(tag.body.len()), tag.body.len(), None, 0),
            DEFINE_BUTTON => {
                if let Some(start) = scripts::button_actions_start(tag) {
                    add(Kind::Button, 0, start, tag.body.len(), None, 0);
                }
            }
            DEFINE_BUTTON2 => {
                for (i, (flags, key, start, end)) in scripts::button_conds(tag).into_iter().enumerate() {
                    add(Kind::ButtonCond, i, start, end, Some(scripts::button_header(flags, key, false)), 0);
                }
            }
            PLACE_OBJECT2 | PLACE_OBJECT3 | PLACE_OBJECT4 => {
                if let Some((_, depth, records, _)) = scripts::clip_actions(tag, version) {
                    for (i, (flags, key, start, end)) in records.into_iter().enumerate() {
                        add(
                            Kind::ClipAction,
                            i,
                            start,
                            end,
                            Some(scripts::clip_header(flags, key, false)),
                            depth,
                        );
                    }
                }
            }
            _ => {}
        }
    });
    entries
}
