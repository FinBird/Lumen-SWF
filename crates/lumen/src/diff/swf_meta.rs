//! Diffing of SWF-level metadata/control tags, symbol/export bindings, and DoABC container metadata.
//!
//! The tag byte layouts live in [`crate::info::meta`]; this module only decides what the diff
//! reports. Submodules: [`swf`] (control/metadata tags), [`bindings`] (SymbolClass +
//! ExportAssets), and [`abc`] (DoABC container metadata).

mod abc;
mod bindings;
mod swf;

use super::{DiffOptions, DiffReport};

pub(super) fn diff_swf_meta(
    old: &crate::Swf,
    new: &crate::Swf,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    swf::diff(old, new, opts, report);
}

pub(super) fn diff_bindings(
    old: &crate::Swf,
    new: &crate::Swf,
    id_map: &super::index::IdMap,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    bindings::diff(old, new, id_map, opts, report);
}

pub(super) fn diff_abc_meta(
    old: &crate::Swf,
    new: &crate::Swf,
    opts: &DiffOptions,
    report: &mut DiffReport,
) {
    abc::diff(old, new, opts, report);
}
#[cfg(test)]
mod tests {
    use crate::abc::{
        Abc, Class, Constants, Instance, MethodBody, MethodInfo, Multiname, Namespace, Script,
        Trait, TraitData,
    };
    use crate::diff::{
        diff_swfs, write_unified, AbcMetaChange, BindingChange, BindingKind, DiffKind, DiffOptions,
        RenderOptions,
    };
    use crate::tags::{code, Tag};
    use crate::types::Rect;
    use crate::{Compression, SaveOptions, Swf};

    fn make_swf(tags: Vec<Tag>) -> Swf {
        let mut all = tags;
        all.push(Tag::new(code::SHOW_FRAME, vec![]));
        all.push(Tag::new(code::END, vec![]));
        let swf = Swf::new(
            10,
            Rect {
                x_min: 0,
                x_max: 16000,
                y_min: 0,
                y_max: 12000,
            },
            24.0,
            1,
            all,
        );
        let bytes = swf
            .save(&SaveOptions {
                compression: Compression::None,
                encrypt: false,
            })
            .unwrap();
        Swf::parse(&bytes).unwrap()
    }

    fn binary(id: u16, data: &[u8]) -> Tag {
        let mut body = id.to_le_bytes().to_vec();
        body.extend([0; 4]);
        body.extend_from_slice(data);
        Tag::new(code::DEFINE_BINARY_DATA, body)
    }

    fn symbol_class(entries: &[(u16, &str)]) -> Tag {
        let mut body = (entries.len() as u16).to_le_bytes().to_vec();
        for &(id, name) in entries {
            body.extend(id.to_le_bytes());
            body.extend_from_slice(name.as_bytes());
            body.push(0);
        }
        Tag::new(code::SYMBOL_CLASS, body)
    }

    fn export_assets(entries: &[(u16, &str)]) -> Tag {
        let mut body = (entries.len() as u16).to_le_bytes().to_vec();
        for &(id, name) in entries {
            body.extend(id.to_le_bytes());
            body.extend_from_slice(name.as_bytes());
            body.push(0);
        }
        Tag::new(code::EXPORT_ASSETS, body)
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

    fn simple_abc(class_name: &str) -> Vec<u8> {
        let mut abc = Abc {
            minor: 16,
            major: 46,
            constants: Constants {
                strings: vec![String::new(), class_name.to_string(), String::new()],
                namespaces: vec![
                    Namespace { kind: 0, name: 0 },
                    Namespace {
                        kind: 0x16,
                        name: 2,
                    },
                ],
                ns_sets: vec![vec![]],
                multinames: vec![
                    Multiname::QName {
                        attr: false,
                        ns: 1,
                        name: 1,
                    },
                    Multiname::QName {
                        attr: false,
                        ns: 1,
                        name: 1,
                    },
                ],
                ..Default::default()
            },
            methods: vec![
                MethodInfo {
                    param_types: vec![],
                    return_type: 0,
                    name: 0,
                    flags: 0,
                    optional: vec![],
                    param_names: vec![],
                },
                MethodInfo {
                    param_types: vec![],
                    return_type: 0,
                    name: 0,
                    flags: 0,
                    optional: vec![],
                    param_names: vec![],
                },
                MethodInfo {
                    param_types: vec![],
                    return_type: 0,
                    name: 0,
                    flags: 0,
                    optional: vec![],
                    param_names: vec![],
                },
            ],
            metadata: vec![],
            instances: vec![Instance {
                name: 1,
                super_name: 0,
                flags: 0,
                protected_ns: 0,
                interfaces: vec![],
                iinit: 0,
                traits: vec![],
            }],
            classes: vec![Class {
                cinit: 1,
                traits: vec![],
            }],
            scripts: vec![Script {
                init: 2,
                traits: vec![Trait {
                    name: 1,
                    attrs: 0,
                    data: TraitData::Class {
                        slot_id: 1,
                        class: 0,
                    },
                    metadata: vec![],
                }],
            }],
            bodies: vec![
                MethodBody {
                    method: 0,
                    max_stack: 1,
                    max_regs: 1,
                    init_scope_depth: 0,
                    max_scope_depth: 1,
                    code: vec![0x47],
                    exceptions: vec![],
                    traits: vec![],
                },
                MethodBody {
                    method: 1,
                    max_stack: 1,
                    max_regs: 1,
                    init_scope_depth: 0,
                    max_scope_depth: 1,
                    code: vec![0x47],
                    exceptions: vec![],
                    traits: vec![],
                },
                MethodBody {
                    method: 2,
                    max_stack: 1,
                    max_regs: 1,
                    init_scope_depth: 0,
                    max_scope_depth: 1,
                    code: vec![0x47],
                    exceptions: vec![],
                    traits: vec![],
                },
            ],
            body_of: vec![Some(0), Some(1), Some(2)],
        };
        let _ = &mut abc;
        abc.to_bytes()
    }

    #[test]
    fn swf_meta_diffs_control_and_metadata_tags() {
        let old = make_swf(vec![
            Tag::new(code::FILE_ATTRIBUTES, 0x08u32.to_le_bytes().to_vec()),
            Tag::new(code::SCRIPT_LIMITS, [100, 0, 15, 0].to_vec()),
            Tag::new(code::METADATA, b"<rdf>a\r\nb</rdf>\0".to_vec()),
            Tag::new(code::SET_BACKGROUND_COLOR, vec![0x11, 0x22, 0x33]),
        ]);
        let new = make_swf(vec![
            Tag::new(code::FILE_ATTRIBUTES, 0x09u32.to_le_bytes().to_vec()),
            Tag::new(code::SCRIPT_LIMITS, [200, 0, 15, 0].to_vec()),
            Tag::new(code::METADATA, b"<rdf>a\nb</rdf>\0".to_vec()),
            Tag::new(code::SET_BACKGROUND_COLOR, vec![0x44, 0x55, 0x66]),
        ]);
        let opts = DiffOptions {
            kinds: [DiffKind::Swf].into(),
            ..Default::default()
        };
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.swf.len(), 3, "{report:#?}");
        assert!(report
            .swf
            .iter()
            .any(|f| f.field == "file_attributes.use_network"
                && f.old == "false"
                && f.new == "true"));
        assert!(report
            .swf
            .iter()
            .any(|f| f.field == "script_limits.max_recursion_depth"
                && f.old == "100"
                && f.new == "200"));
        assert!(report
            .swf
            .iter()
            .any(|f| f.field == "background_color" && f.old == "#112233" && f.new == "#445566"));
        // Normalized CRLF -> LF in Metadata means no metadata diff.
        assert!(!report.swf.iter().any(|f| f.field == "metadata"));
        assert_eq!(report.summary.modified, 3);

        let mut text = Vec::new();
        write_unified(&report, &mut text, &RenderOptions::default()).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(text.contains("[swf]"), "{text}");
    }

    #[test]
    fn bindings_diff_suppresses_non_semantic_id_shift_and_tracks_docclass() {
        let old = make_swf(vec![
            binary(7, b"same"),
            symbol_class(&[(0, "OldMain"), (7, "assets.Item")]),
            export_assets(&[(7, "item_export")]),
        ]);
        let new = make_swf(vec![
            binary(8, b"same"),
            symbol_class(&[(0, "NewMain"), (8, "assets.Item")]),
            export_assets(&[(8, "item_export")]),
        ]);
        let opts = DiffOptions {
            kinds: [DiffKind::Bindings].into(),
            ..Default::default()
        };
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.bindings.len(), 2, "{report:#?}");
        assert!(report
            .bindings
            .iter()
            .any(|b| b.kind == BindingKind::DocumentClass
                && b.name == "OldMain"
                && matches!(b.change, BindingChange::Removed { .. })));
        assert!(report
            .bindings
            .iter()
            .any(|b| b.kind == BindingKind::DocumentClass
                && b.name == "NewMain"
                && matches!(b.change, BindingChange::Added { .. })));
        assert_eq!(
            (
                report.summary.added,
                report.summary.removed,
                report.summary.modified
            ),
            (1, 1, 0)
        );

        // With show_non_semantic, the 7 -> 8 shift surfaces on both SymbolClass and ExportAsset.
        let shown = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Bindings].into(),
                show_non_semantic: true,
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(shown.bindings.len(), 4, "{shown:#?}");
        assert_eq!(shown.summary.modified, 2);
    }

    #[test]
    fn abc_meta_detects_flags_entry_point_and_lossy_strings() {
        let mut abc1 = simple_abc("MainA");
        let mut abc2 = simple_abc("MainB");
        // Both valid, different flags and entry point.
        let old = make_swf(vec![do_abc2(1, "frame1", &abc1)]);
        let new = make_swf(vec![do_abc2(0, "frame1", &abc2)]);
        let opts = DiffOptions {
            kinds: [DiffKind::Abc].into(),
            ..Default::default()
        };
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.abc.len(), 1, "{report:#?}");
        let AbcMetaChange::Modified { details } = &report.abc[0].change else {
            panic!("{report:#?}");
        };
        assert!(details
            .iter()
            .any(|d| d.field == "flags" && d.old == "LazyInitialize" && d.new == "none"));
        assert!(details.iter().any(|d| d.field == "entry_point"
            && d.old.contains("MainA")
            && d.new.contains("MainB")));

        // Corrupt ABCs with identical container headers produce zero [abc] diffs and no incomplete error.
        let broken1 = make_swf(vec![do_abc2(1, "broken", b"\xde\xad\xbe\xef")]);
        let broken2 = make_swf(vec![do_abc2(1, "broken", b"\x00\x01\x02\x03")]);
        let report = diff_swfs(&broken1, &broken2, &opts).unwrap();
        assert!(report.abc.is_empty(), "{report:#?}");
        assert!(report.incomplete.is_empty(), "{report:#?}");

        // Invalid-UTF-8 string bytes that decode to the same lossy string still differ via raw hash.
        abc1.clear();
        abc2.clear();
        let make_lossy = |bad: [u8; 2]| -> Vec<u8> {
            let mut d = Vec::new();
            d.extend_from_slice(&16u16.to_le_bytes());
            d.extend_from_slice(&46u16.to_le_bytes());
            d.extend_from_slice(&[1, 1, 1]); // ints, uints, doubles
            d.extend_from_slice(&[2, 2]); // strings count 2, len 2
            d.extend_from_slice(&bad);
            d.extend_from_slice(&[1, 1, 1, 0, 0, 0, 0, 0]); // ns, nsset, mn, method, meta, inst, script, body
            d
        };
        let l1 = make_swf(vec![do_abc2(1, "lossy", &make_lossy([0xff, 0xfe]))]);
        let l2 = make_swf(vec![do_abc2(1, "lossy", &make_lossy([0x80, 0x81]))]);
        let report = diff_swfs(&l1, &l2, &opts).unwrap();
        assert_eq!(report.abc.len(), 1, "{report:#?}");
        let AbcMetaChange::Modified { details } = &report.abc[0].change else {
            panic!("{report:#?}");
        };
        assert!(details
            .iter()
            .any(|d| d.field == "lossy_strings" && d.old != d.new));
    }

    #[test]
    fn check_added_assets_with_bindings() {
        let old = make_swf(vec![]);
        let new = make_swf(vec![
            binary(10, b"exported"),
            export_assets(&[(10, "assets.Exported")]),
            binary(11, b"linked"),
            symbol_class(&[(11, "assets.Linked")]),
        ]);
        let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
        assert_eq!(report.assets.len(), 2, "{report:#?}");
        assert_eq!(report.bindings.len(), 2, "{report:#?}");
        assert_eq!(report.summary.added, 4, "{report:#?}");
    }

    #[test]
    fn unnamed_abc_exact_raw_pairing_keeps_retained_second() {
        let first = simple_abc("Alpha");
        let second = simple_abc("Beta");
        let opts = DiffOptions {
            kinds: [DiffKind::Abc].into(),
            ..Default::default()
        };

        // Deleting the first unnamed container reports exactly that container as removed
        // at its own path; the retained second container stays paired with itself instead
        // of being re-attributed to the removed slot.
        let old = make_swf(vec![do_abc(&first), do_abc(&second)]);
        let new = make_swf(vec![do_abc(&second)]);
        let report = diff_swfs(&old, &new, &opts).unwrap();
        assert_eq!(report.abc.len(), 1, "{report:#?}");
        assert!(
            matches!(report.abc[0].change, AbcMetaChange::Removed { .. }),
            "{report:#?}"
        );
        assert_eq!(report.abc[0].location, "[0]", "{report:#?}");
        assert_eq!(
            (
                report.summary.added,
                report.summary.removed,
                report.summary.modified
            ),
            (0, 1, 0),
            "{report:#?}"
        );

        // The mirrored comparison is the insertion-at-front case: the retained second
        // still pairs with itself and the new first is added at its own path.
        let mirrored = diff_swfs(&new, &old, &opts).unwrap();
        assert_eq!(mirrored.abc.len(), 1, "{mirrored:#?}");
        assert!(
            matches!(mirrored.abc[0].change, AbcMetaChange::Added { .. }),
            "{mirrored:#?}"
        );
        assert_eq!(mirrored.abc[0].location, "[0]", "{mirrored:#?}");
        assert_eq!(
            (
                mirrored.summary.added,
                mirrored.summary.removed,
                mirrored.summary.modified
            ),
            (1, 0, 0),
            "{mirrored:#?}"
        );

        // A path filter still sees only the side on which the container actually exists.
        let filtered = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Abc].into(),
                filter: Some("[1]".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert!(filtered.abc.is_empty(), "{filtered:#?}");

        // Unnamed DoABC2 (empty name) containers follow the same exact-raw rule.
        let old2 = make_swf(vec![do_abc2(0, "", &first), do_abc2(0, "", &second)]);
        let new2 = make_swf(vec![do_abc2(0, "", &second)]);
        let report2 = diff_swfs(&old2, &new2, &opts).unwrap();
        assert_eq!(report2.abc.len(), 1, "{report2:#?}");
        assert!(
            matches!(report2.abc[0].change, AbcMetaChange::Removed { .. }),
            "{report2:#?}"
        );
        assert_eq!(report2.abc[0].location, "[0]", "{report2:#?}");
    }

    #[test]
    fn rdf_metadata_diffs_one_field_per_changed_leaf() {
        let doc = |date: &str, creator: &str| {
            format!(
                "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\">\n  <rdf:Description rdf:about=\"\">\n    <dc:date>{date}</dc:date>\n    <dc:creator>{creator}</dc:creator>\n  </rdf:Description>\n</rdf:RDF>\0"
            )
            .into_bytes()
        };
        let old = make_swf(vec![Tag::new(code::METADATA, doc("2024-6-21", "tool-a"))]);
        let new = make_swf(vec![Tag::new(code::METADATA, doc("2026-10-30", "tool-a"))]);
        let report = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Swf].into(),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(report.swf.len(), 1, "{report:#?}");
        assert_eq!(report.swf[0].field, "metadata.dc:date", "{report:#?}");
        assert_eq!(
            (report.swf[0].old.as_str(), report.swf[0].new.as_str()),
            ("2024-6-21", "2026-10-30")
        );
    }

    #[test]
    fn rdf_metadata_keeps_the_raw_field_when_the_element_tree_differs() {
        let doc = |date: &str, extra: &str| {
            format!(
                "<rdf:RDF><rdf:Description><dc:date>{date}</dc:date>{extra}</rdf:Description></rdf:RDF>\0"
            )
            .into_bytes()
        };
        let old = make_swf(vec![Tag::new(code::METADATA, doc("2024-6-21", ""))]);
        let new = make_swf(vec![Tag::new(
            code::METADATA,
            doc("2024-6-21", "<dc:creator>tool-b</dc:creator>"),
        )]);
        let report = diff_swfs(
            &old,
            &new,
            &DiffOptions {
                kinds: [DiffKind::Swf].into(),
                ..Default::default()
            },
        )
        .unwrap();
        // One side has an element the other does not: the whole document stays the field, so the
        // added element cannot vanish from the report.
        assert_eq!(report.swf.len(), 1, "{report:#?}");
        assert_eq!(report.swf[0].field, "metadata", "{report:#?}");
        assert!(report.swf[0].new.contains("dc:creator"), "{report:#?}");
    }
}
