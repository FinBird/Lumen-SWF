use lumen::abc::decomp::BigStackPool;
use lumen::abc::{ns_kind, pool, Abc, Class, Instance, MethodBody, MethodInfo, Script, Trait, TraitData};
use lumen::diff::{
    diff_swfs, diff_swfs_with_pool, write_stat, write_unified, AssetChange, CodeViewKind, DiffKind, DiffOptions, DiffReport,
    FallbackReason, ScriptChange, ScriptMode, SemanticVerdict, UnitDiff,
};
use lumen::export::Kind;
use lumen::tags::code;
use lumen::types::Rect;
use lumen::{Compression, SaveOptions, Swf, Tag};

fn swf(rate: f32, mut tags: Vec<Tag>) -> Swf {
    tags.extend([Tag::new(code::SHOW_FRAME, vec![]), Tag::new(code::END, vec![])]);
    let swf = Swf::new(
        10,
        Rect {
            x_min: 0,
            x_max: 800,
            y_min: 0,
            y_max: 600,
        },
        rate,
        1,
        tags,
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

fn export_name(id: u16, name: &str) -> Tag {
    let mut body = 1u16.to_le_bytes().to_vec();
    body.extend(id.to_le_bytes());
    body.extend_from_slice(name.as_bytes());
    body.push(0);
    Tag::new(code::EXPORT_ASSETS, body)
}

#[test]
fn compares_header_and_aligns_binary_assets_by_name_and_content() {
    let old = swf(24.0, vec![binary(3, b"same"), binary(7, b"old bytes"), export_name(7, "payload")]);
    let new = swf(30.0, vec![binary(4, b"same"), binary(8, b"new bytes"), export_name(8, "payload")]);
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    assert!(
        report.header.iter().any(|field| field.old == "24" && field.new == "30"),
        "{:?}",
        report.header
    );
    assert_eq!(report.summary.cosmetic_suppressed, 1);
    assert_eq!(report.assets.len(), 1);
    assert_eq!(report.assets[0].key, "payload");
    assert!(matches!(
        report.assets[0].change,
        AssetChange::Modified {
            old_id: Some(7),
            new_id: Some(8),
            ..
        }
    ));
    let opts = DiffOptions {
        kinds: [DiffKind::Export(Kind::BinaryData)].into(),
        show_cosmetic: true,
        ..Default::default()
    };
    let shown = diff_swfs(&old, &new, &opts).unwrap();
    assert!(shown.header.is_empty());
    assert!(shown
        .assets
        .iter()
        .any(|asset| matches!(asset.change, AssetChange::IdShifted { old_id: 3, new_id: 4, .. })));
}

fn method(abc: &mut Abc, bytes: &[u8]) -> usize {
    let method = abc.methods.len();
    abc.methods.push(MethodInfo {
        param_types: vec![],
        return_type: 0,
        name: 0,
        flags: 0,
        optional: vec![],
        param_names: vec![],
    });
    abc.body_of.push(Some(abc.bodies.len()));
    abc.bodies.push(MethodBody {
        method,
        max_stack: 4,
        max_regs: 4,
        init_scope_depth: 0,
        max_scope_depth: 2,
        code: bytes.to_vec(),
        exceptions: vec![],
        traits: vec![],
    });
    method
}

fn as3(class: &str, body: &[u8], reorder_methods: bool) -> Swf {
    let mut abc = Abc::empty();
    let early = reorder_methods.then(|| method(&mut abc, body));
    let script_init = method(&mut abc, &[0x47]);
    let cinit = method(&mut abc, &[0x47]);
    let iinit = method(&mut abc, &[0x47]);
    let run = early.unwrap_or_else(|| method(&mut abc, body));
    let package = pool::ns(&mut abc, ns_kind::PACKAGE, "demo");
    let name = pool::qname(&mut abc, package, class);
    let run_name = pool::qname(&mut abc, package, "run");
    abc.instances.push(Instance {
        name,
        super_name: 0,
        flags: 0,
        protected_ns: 0,
        interfaces: vec![],
        iinit,
        traits: vec![],
    });
    abc.classes.push(Class {
        cinit,
        traits: vec![Trait {
            name: run_name,
            attrs: 0,
            data: TraitData::Method { disp_id: 0, method: run },
            metadata: vec![],
        }],
    });
    abc.scripts.push(Script {
        init: script_init,
        traits: vec![Trait {
            name,
            attrs: 0,
            data: TraitData::Class { slot_id: 0, class: 0 },
            metadata: vec![],
        }],
    });
    let mut bytes = vec![0; 5];
    bytes.extend(abc.to_bytes());
    swf(24.0, vec![Tag::new(code::DO_ABC2, bytes)])
}

fn scripts() -> DiffOptions {
    DiffOptions {
        kinds: [DiffKind::Export(Kind::Scripts)].into(),
        ..Default::default()
    }
}

fn only_unit(report: &DiffReport) -> &UnitDiff {
    assert_eq!(report.scripts.len(), 1, "{report:#?}");
    let ScriptChange::Modified { units, .. } = &report.scripts[0].change else {
        panic!("{report:#?}")
    };
    assert_eq!(units.len(), 1, "{report:#?}");
    &units[0]
}

#[test]
fn skips_relocated_method_indices_and_normalizes_registers_and_offsets() {
    let code = [0x24, 7, 0xd5, 0x10, 0, 0, 0, 0xd1, 0x48];
    let old = as3("Test", &code, false);
    let reordered = as3("Test", &code, true);
    let opts = scripts();
    let same = diff_swfs(&old, &reordered, &opts).unwrap();
    assert!(!same.has_differences(), "{same:#?}");
    assert_eq!(same.summary.cosmetic_suppressed, 0);

    let new_code = [0x02, 0x24, 7, 0xd6, 0x10, 1, 0, 0, 0x02, 0xd2, 0x48];
    let new = as3("Test", &new_code, true);
    let hidden = diff_swfs(&old, &new, &opts).unwrap();
    assert!(!hidden.has_differences(), "{hidden:#?}");
    assert_eq!(hidden.summary.cosmetic_suppressed, 1);

    let shown = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            show_cosmetic: true,
            ..opts.clone()
        },
    )
    .unwrap();
    assert_eq!(only_unit(&shown).verdict, SemanticVerdict::CosmeticOnly);
    assert!(only_unit(&shown).views.iter().any(|view| !view.hunks.is_empty()));
    let strict = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            strict: true,
            script_mode: ScriptMode::Pcode,
            ..opts
        },
    )
    .unwrap();
    let unit = only_unit(&strict);
    assert_eq!(unit.name, "static run");
    assert_eq!(unit.views[0].kind, CodeViewKind::RawPcode);
    assert!(!unit.views[0].hunks.is_empty());
}

#[test]
fn auto_emits_actionscript_for_a_healthy_changed_body() {
    let old = as3("Test", &[0x24, 7, 0x48], false);
    let new = as3("Test", &[0x24, 8, 0x48], true);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    let unit = only_unit(&report);
    assert_eq!(unit.name, "static run");
    assert_eq!(
        unit.verdict,
        SemanticVerdict::Changed {
            signature: false,
            metadata: false,
            body: true
        }
    );
    assert_eq!(unit.views[0].kind, CodeViewKind::As);
    assert_eq!(unit.views[0].fallback, None);
    let mut text = Vec::new();
    write_unified(&report, &mut text).unwrap();
    let text = String::from_utf8(text).unwrap();
    assert!(
        text.lines()
            .any(|line| line.strip_prefix('-').is_some_and(|s| s.trim() == "return 7;")),
        "{text}"
    );
    assert!(
        text.lines()
            .any(|line| line.strip_prefix('+').is_some_and(|s| s.trim() == "return 8;")),
        "{text}"
    );
}

#[test]
fn degraded_body_falls_back_and_parallel_text_is_identical() {
    let old = as3("Test", &[0x24, 7, 0x48], false);
    let new = as3("Test", &[0xd0, 0x30, 0x2d, 0x80], false);
    let opts = scripts();
    let one = BigStackPool::new(1, 32 << 20).unwrap();
    let four = BigStackPool::new(4, 32 << 20).unwrap();
    let report = diff_swfs_with_pool(&one, &old, &new, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(unit.views[0].kind, CodeViewKind::NormalizedPcode);
    assert_eq!(unit.views[0].fallback, Some(FallbackReason::NewDegraded));
    assert_eq!(report.summary.fallback_to_pcode, 1);
    for pool in [&one, &four, &four] {
        let repeated = diff_swfs_with_pool(pool, &old, &new, &opts).unwrap();
        assert_eq!(report, repeated);
        for render in [write_unified, write_stat] {
            let (mut a, mut b) = (Vec::new(), Vec::new());
            render(&report, &mut a).unwrap();
            render(&repeated, &mut b).unwrap();
            assert_eq!(a, b);
            assert!(!a.contains(&b'\r') && !a.contains(&0x1b));
        }
    }
    fn public_payload<T: Send + Sync + serde::Serialize>(_: &T) {}
    public_payload(&report);
}

#[test]
fn fuzzy_renames_can_be_disabled_and_filters_follow_both_names() {
    let old = as3("Before", &[0x24, 7, 0x48], false);
    let new = as3("After", &[0x24, 8, 0x48], true);
    let opts = DiffOptions {
        filter: Some("demo.Bef*".into()),
        ..scripts()
    };
    let paired = diff_swfs(&old, &new, &opts).unwrap();
    assert_eq!(paired.summary.renamed, 1, "{paired:#?}");
    assert!(
        matches!(&paired.scripts[0].change, ScriptChange::Renamed { old_key, new_key, similarity_bps: 10_000, .. } if old_key == "demo.Before" && new_key == "demo.After")
    );
    let split = diff_swfs(
        &old,
        &new,
        &DiffOptions {
            rename_threshold_bps: 0,
            ..scripts()
        },
    )
    .unwrap();
    assert_eq!((split.summary.removed, split.summary.added, split.summary.renamed), (1, 1, 0));
}

#[test]
fn rename_matching_handles_recursive_method_references() {
    let old = as3("Before", &[0x40, 3, 0x48], false);
    let new = as3("After", &[0x40, 0, 0x48], true);
    let report = diff_swfs(&old, &new, &scripts()).unwrap();
    assert_eq!(report.summary.renamed, 1, "{report:#?}");
}

#[test]
fn clip_action_edits_do_not_also_change_frame_assets() {
    use lumen::action::compile::{compile, Target};

    let movie = |text: &str, depth: u16| {
        let actions = compile(text, 10, Target::Actions, &[], None).unwrap().actions.to_bytes();
        let load = (1u32 << 24).to_be_bytes();
        let mut place = vec![0x81]; // Move an existing placement with clip actions.
        place.extend(depth.to_le_bytes());
        place.extend([0, 0]); // Reserved.
        place.extend(load); // All clip events.
        place.extend(load); // onClipEvent(load).
        place.extend((actions.len() as u32).to_le_bytes());
        place.extend(actions);
        place.extend([0; 4]);
        swf(24.0, vec![Tag::new(code::PLACE_OBJECT2, place)])
    };
    let old = movie("trace(\"before\");", 1);
    let new = movie("trace(\"a longer replacement\");", 1);
    let report = diff_swfs(&old, &new, &DiffOptions::default()).unwrap();
    assert_eq!(report.scripts.len(), 1, "{report:#?}");
    assert!(report.assets.is_empty(), "{report:#?}");
    let moved = movie("trace(\"a longer replacement\");", 2);
    let report = diff_swfs(&new, &moved, &DiffOptions::default()).unwrap();
    assert!(report.assets.iter().any(|asset| asset.kind == Kind::Frames), "{report:#?}");
}

#[test]
fn matches_avm1_frame_scripts_and_emits_both_views() {
    use lumen::action::compile::{compile, Target};
    let movie = |text: &str| {
        let actions = compile(text, 10, Target::Actions, &[], None).unwrap().actions.to_bytes();
        swf(24.0, vec![Tag::new(code::DO_ACTION, actions)])
    };
    let old = movie("trace(\"before\");");
    let new = movie("trace(\"after\");");
    let opts = DiffOptions {
        script_mode: ScriptMode::Both,
        ..scripts()
    };
    let report = diff_swfs(&old, &new, &opts).unwrap();
    let unit = only_unit(&report);
    assert_eq!(report.scripts[0].key, "frame_1/DoAction");
    assert_eq!(
        unit.views.iter().map(|v| v.kind).collect::<Vec<_>>(),
        [CodeViewKind::As, CodeViewKind::NormalizedPcode]
    );
    assert!(unit.views.iter().all(|v| !v.hunks.is_empty()));
}
