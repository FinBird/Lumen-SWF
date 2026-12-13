//! Diff rendering: the public entry points live here; the formatters themselves are in
//! [`readable`], and the formatting helpers in [`style`].

mod readable;
mod style;

pub(super) use readable::{format_json, format_stat, format_unified};

#[cfg(test)]
mod tests {
    use super::readable::{
        footer_tip, format_unified, inspect_command, readable_line, short_hash, shorten_blake3,
        trivial_initializer,
    };
    use crate::diff::{
        CodeViewDiff, CodeViewKind, DiffLine, DiffReport, FallbackReason, FieldChange,
        RenderOptions, ReportMode, ScriptChange, ScriptDiff, ScriptLanguage, SemanticVerdict,
        TextHunk, UnitDiff,
    };

    fn script(structure: Vec<FieldChange>, units: Vec<UnitDiff>) -> ScriptDiff {
        ScriptDiff {
            key: "demo.Example".into(),
            language: ScriptLanguage::As3,
            change: ScriptChange::Modified { structure, units },
            frame_event_shifts: Vec::new(),
        }
    }

    fn modified_unit(name: &str) -> UnitDiff {
        UnitDiff {
            name: name.into(),
            verdict: SemanticVerdict::Changed {
                signature: false,
                metadata: false,
                body: true,
            },
            views: Vec::new(),
        }
    }

    #[test]
    fn qnames_collapse_to_the_name_action_script_writes() {
        assert_eq!(
            readable_line("QName(PackageNamespace(\"\"),\"Foo\")"),
            "Foo"
        );
        assert_eq!(
            readable_line("QName(PackageNamespace(\"a.b\"),\"Foo\")"),
            "a.b.Foo"
        );
        assert_eq!(
            readable_line("QName(PrivateNamespace(null,\"4\"),\"_x\")"),
            "private _x"
        );
        assert_eq!(
            readable_line("QName(ProtectedNamespace(\"pkg:Cls\"),\"x\")"),
            "protected x"
        );
        // A namespace shape the renderer cannot turn into an identifier keeps the descriptor.
        assert_eq!(
            readable_line("QName(ExplicitNamespace(\"x\"),\"y\")"),
            "QName(ExplicitNamespace(\"x\"),\"y\")"
        );
        assert_eq!(readable_line("ProtectedNamespace(\"pkg:Cls\")"), "pkg:Cls");
    }

    #[test]
    fn a_default_signature_loses_the_descriptor_noise_but_keeps_real_flags() {
        assert_eq!(
            readable_line("signature method [attributes 0] () -> QName(PackageNamespace(\"\"),\"void\") [flags 00]"),
            "signature () -> void"
        );
        assert_eq!(
            readable_line(
                "signature method [attributes 0] (a: QName(PackageNamespace(\"\"),\"int\")) -> QName(PackageNamespace(\"\"),\"void\") [flags 0b]"
            ),
            "signature (a: int) -> void [flags 0b]"
        );
    }

    #[test]
    fn a_trait_field_drops_the_owner_it_already_names() {
        // The field name carries the trait, so the repeated `QName(...)` in front of the value goes.
        assert_eq!(
            readable_line(
                "trait run (method): QName(PackageNamespace(\"demo\"),\"run\") method [attributes 0] () -> QName(PackageNamespace(\"\"),\"void\") [flags 00]"
            ),
            "trait run (method): method () -> void"
        );
        // A descriptor naming some other trait is a real value, not a repetition.
        assert_eq!(
            readable_line(
                "trait run (method): QName(PackageNamespace(\"demo\"),\"other\") [flags 00]"
            ),
            "trait run (method): demo.other"
        );
    }

    #[test]
    fn an_as2_source_line_is_left_alone() {
        assert_eq!(readable_line("trace(\"a: b\");"), "trace(\"a: b\");");
        assert_eq!(readable_line("var count: int = 3;"), "var count: int = 3;");
    }

    #[test]
    fn as2_source_keeps_descriptor_like_literals_in_semantic_mode() {
        let literal =
            "trace('x [flags 00] [attributes 0] QName(PackageNamespace(\"demo\"),\"run\")');";
        let report = DiffReport {
            mode: ReportMode::Semantic,
            scripts: vec![
                ScriptDiff {
                    key: "frame_1".into(),
                    language: ScriptLanguage::As2,
                    change: ScriptChange::Added {
                        hunks: vec![TextHunk {
                            old_start: 0,
                            old_lines: 0,
                            new_start: 1,
                            new_lines: 1,
                            header_note: None,
                            lines: vec![DiffLine::Insert(literal.into())],
                        }],
                    },
                    frame_event_shifts: Vec::new(),
                },
                script(
                    vec![FieldChange {
                        field: "trait run (method)".into(),
                        old: "QName(PackageNamespace(\"demo\"),\"run\") method [attributes 0] () -> QName(PackageNamespace(\"\"),\"void\") [flags 00]".into(),
                        new: "QName(PackageNamespace(\"demo\"),\"run\") method [attributes 0] () -> QName(PackageNamespace(\"\"),\"int\") [flags 00]".into(),
                    }],
                    Vec::new(),
                ),
            ],
            ..DiffReport::default()
        };
        let mut text = Vec::new();
        format_unified(&report, &mut text, &RenderOptions::default()).unwrap();
        let text = String::from_utf8(text).unwrap();
        // AS2 is verbatim source: the literal survives byte for byte in semantic mode.
        assert!(text.contains(&format!("+{literal}")), "{text}");
        // AS3 still goes through the descriptor cleanup.
        assert!(
            text.contains("+ trait run (method): method () -> int"),
            "{text}"
        );
    }

    #[test]
    fn a_bare_initializer_hunk_is_trivial_and_a_real_one_is_not() {
        let hunk = |note: &str, line: &str| TextHunk {
            old_start: 0,
            old_lines: 0,
            new_start: 1,
            new_lines: 1,
            header_note: Some(note.to_owned()),
            lines: vec![DiffLine::Insert(line.to_owned())],
        };
        assert!(trivial_initializer(&hunk(
            "class initializer [as]",
            "signature () -> * [flags 00]"
        )));
        assert!(!trivial_initializer(&hunk(
            "class initializer [as]",
            "signature () -> void [flags 00]"
        )));
        assert!(!trivial_initializer(&hunk(
            "structure",
            "signature () -> * [flags 00]"
        )));
    }

    #[test]
    fn digests_are_shortened_to_twelve_hex_digits() {
        let hash = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        assert_eq!(short_hash(hash), "0123456789ab");
        assert_eq!(short_hash("short"), "short");
        assert_eq!(
            shorten_blake3(&format!("frames:root (12 codes, blake3 {hash})")),
            "frames:root (12 codes, blake3 0123456789ab)"
        );
    }

    #[test]
    fn the_closing_hint_names_the_inputs_and_the_new_side_only_when_it_differs() {
        let report = DiffReport {
            scripts: vec![script(Vec::new(), vec![modified_unit("static run")])],
            ..DiffReport::default()
        };
        // The default options print placeholder inputs and no new-side command.
        let plain = footer_tip(&report, &RenderOptions::default()).unwrap();
        assert_eq!(
            plain,
            "# Tip: inspect bytecode with: lumen-swf-cli pcode OLD.swf \"demo.Example\" --method \"static run\""
        );
        let labeled = footer_tip(
            &report,
            &RenderOptions {
                old_label: Some("old.swf".into()),
                new_label: Some("new.swf".into()),
                ..Default::default()
            },
        )
        .unwrap();
        assert_eq!(
            labeled,
            "# Tip: inspect bytecode with: lumen-swf-cli pcode old.swf \"demo.Example\" --method \"static run\" (new side: lumen-swf-cli pcode new.swf \"demo.Example\" --method \"static run\")"
        );
        // A script with no unit has nothing to name: no hint rather than a misleading one.
        let empty = DiffReport {
            scripts: vec![script(Vec::new(), Vec::new())],
            ..DiffReport::default()
        };
        assert!(footer_tip(&empty, &RenderOptions::default()).is_none());
    }

    #[test]
    fn the_per_unit_hint_uses_the_caller_labels_and_quotes_paths() {
        // A unit that fell back to p-code is the only one that prints its own hint.
        let mut unit = modified_unit("static run");
        unit.views.push(CodeViewDiff {
            kind: CodeViewKind::NormalizedPcode,
            fallback: Some(FallbackReason::OldDegraded),
            pcode_similarity_bps: None,
            hunks: Vec::new(),
        });
        let report = DiffReport {
            scripts: vec![script(Vec::new(), vec![unit])],
            ..DiffReport::default()
        };

        let render = |opts: &RenderOptions| {
            let mut text = Vec::new();
            format_unified(&report, &mut text, opts).unwrap();
            String::from_utf8(text).unwrap()
        };
        let plain = render(&RenderOptions::default());
        assert!(
            plain.contains("    # inspect: lumen-swf-cli pcode OLD.swf \"demo.Example\" --method \"static run\""),
            "the placeholder label is the default: {plain}"
        );

        // A real path label replaces the placeholder, exactly as the footer tip already does.
        let labeled = render(&RenderOptions {
            old_label: Some("old.swf".into()),
            ..Default::default()
        });
        assert!(
            labeled.contains("    # inspect: lumen-swf-cli pcode old.swf \"demo.Example\" --method \"static run\""),
            "the per-unit hint must read the caller label: {labeled}"
        );
        assert!(
            !labeled.contains("OLD.swf"),
            "no placeholder may survive a real label: {labeled}"
        );
        // A unit that printed its own hint suppresses the section footer: one command is enough.
        assert!(
            !labeled.contains("# Tip:"),
            "the per-unit hint replaces the footer: {labeled}"
        );
    }

    #[test]
    fn inspect_commands_quote_paths_that_need_shell_quoting() {
        // A plain label needs no quoting, a path with spaces or a quote character does.
        assert_eq!(
            inspect_command("old.swf", "demo.Example", "static run"),
            "lumen-swf-cli pcode old.swf \"demo.Example\" --method \"static run\""
        );
        assert_eq!(
            inspect_command("C:\\Program Files\\old.swf", "demo.Example", "static run"),
            "lumen-swf-cli pcode 'C:\\Program Files\\old.swf' \"demo.Example\" --method \"static run\""
        );
        // A path already holding a double quote cannot be double-quoted without rewriting it.
        assert_eq!(
            inspect_command("weird\"name.swf", "demo.Example", "static run"),
            "lumen-swf-cli pcode 'weird\"name.swf' \"demo.Example\" --method \"static run\""
        );
        assert_eq!(
            inspect_command("dir with/it's.swf", "demo.Example", "static run"),
            "lumen-swf-cli pcode 'dir with/it'\\''s.swf' \"demo.Example\" --method \"static run\""
        );
        // A supplied shell-special character is quoted, never left to be expanded.
        assert_eq!(
            inspect_command("$HOME/a&b;c.swf", "demo.Example", "static run"),
            "lumen-swf-cli pcode '$HOME/a&b;c.swf' \"demo.Example\" --method \"static run\""
        );
    }

    #[test]
    fn a_pcode_report_keeps_the_raw_descriptors_in_its_script_text() {
        let structure = FieldChange {
            field: "trait run (method)".into(),
            old: "QName(PackageNamespace(\"demo\"),\"run\") method [attributes 0] () -> QName(PackageNamespace(\"\"),\"void\") [flags 00]".into(),
            new: "QName(PackageNamespace(\"demo\"),\"run\") method [attributes 0] () -> QName(PackageNamespace(\"\"),\"int\") [flags 00]".into(),
        };
        let render = |mode| {
            let report = DiffReport {
                mode,
                scripts: vec![script(vec![structure.clone()], Vec::new())],
                ..DiffReport::default()
            };
            let mut text = Vec::new();
            format_unified(&report, &mut text, &RenderOptions::default()).unwrap();
            String::from_utf8(text).unwrap()
        };
        let semantic = render(ReportMode::Semantic);
        assert!(
            semantic.contains("+ trait run (method): method () -> int"),
            "{semantic}"
        );
        let pcode = render(ReportMode::Pcode);
        assert!(
            pcode.contains("QName(PackageNamespace(\"demo\"),\"run\")"),
            "{pcode}"
        );
        assert!(!pcode.contains("trait run (method): method"), "{pcode}");
    }

    #[test]
    fn output_is_always_plain_text() {
        // The renderer never emits ANSI escapes: a pipe, a file, or a diff tool reading the
        // output always gets the exact bytes.
        let report = DiffReport {
            scripts: vec![script(Vec::new(), vec![modified_unit("static run")])],
            ..DiffReport::default()
        };
        let mut text = Vec::new();
        format_unified(&report, &mut text, &RenderOptions::default()).unwrap();
        let text = String::from_utf8(text).unwrap();
        assert!(!text.contains('\u{1b}'), "{text:?}");
    }
}
