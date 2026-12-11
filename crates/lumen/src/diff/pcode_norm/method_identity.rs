//! Stable, structural identities for AS3 methods.
//!
//! An identity is text, not a hash. It is meant to survive a rebuild of the same source, and to
//! be usable both as a structured-diff key and as a display label. Every textual field is
//! escaped (`\` and `|`) so the identity can be split on unescaped `|` without ambiguity.
//!
//! Schema, one line per method:
//!
//! ```text
//! script|<script-label>[|#<label-occurrence>]|init
//! script|<script-label>[|#<label-occurrence>]|<trait-kind>|<trait-qname>[|#<owner-occurrence>]
//! class|<class-label>[|#<label-occurrence>]|iinit
//! class|<class-label>[|#<label-occurrence>]|cinit
//! class|<class-label>[|#<label-occurrence>]|<trait-kind>|<trait-qname>[|#<owner-occurrence>]
//! class|<class-label>[|#<label-occurrence>]|static|<trait-kind>|<trait-qname>[|#<owner-occurrence>]
//! <anchor-identity>(|fn#<newfunction-ordinal>)+
//! orphan|<method-signature>|#<signature-occurrence>
//! ```
//!
//! - `<script-label>` is the canonical QName of the script's first `Class` trait, else the
//!   canonical QName of its first trait, else the quoted name of its initializer, else `@script`.
//! - `<class-label>` is the canonical QName of the instance record, or `@class` without one.
//! - A label shared by several scripts/classes gets `|#2`, `|#3`, ... in definition order.
//! - Owners repeated inside one scope (`script`, class instance, class static) get
//!   `|#2`, `|#3`, ... in trait order. Trait kind and static-ness are part of the key, so a
//!   getter and a setter of one QName stay distinct, and an instance trait stays distinct from
//!   a static trait of the same QName.
//! - `<trait-kind>` is [`Trait::kind_name`](crate::abc::Trait::kind_name): `method`, `getter`,
//!   `setter` or `function`.
//! - A method created by `newfunction` (`0x40`) in an already-identified body becomes that body's
//!   identity followed by `|fn#<n>`, where `n` is the ordinal of that instruction among the
//!   body's `newfunction`s (0-based, counted on the decoded stream, so invalid or repeated
//!   references still advance the ordinal). Nested closures append further `|fn#` segments.
//! - A method with no owner, conflicting owners, or several closure parents uses its canonical
//!   signature plus an occurrence ordinal among methods sharing that signature.
//!
//! Anchored methods keep their anchor even when a `newfunction` also creates them; only methods
//! without an unambiguous structural owner use the closure form. `callstatic` and other callees,
//! and callee bodies, never contribute to an owner's identity. All traversal is iterative, and
//! every body is decoded at most once, so deep closure chains, wide graphs and reference cycles
//! terminate in O(methods + decoded bytes).

use std::collections::HashMap;
use std::fmt::Write;
use std::sync::OnceLock;

use rustc_hash::{FxHashMap, FxHashSet};

use crate::abc::names::NameCache;
use crate::abc::opcodes::Disassembly;
use crate::abc::{Abc, Trait, TraitData};

use super::decode_body;

const NEWFUNCTION: u8 = 0x40;

/// Per-method identities for one ABC, indexed by method index.
pub(super) struct MethodIdentities {
    ids: Vec<Option<Identity>>,
}

enum Identity {
    Named(String),
    Closure {
        parent: usize,
        ordinal: usize,
        text: OnceLock<String>,
    },
}

enum Anchor {
    /// Exactly one structural owner; the method may root a closure subtree.
    One(String),
    /// Several conflicting owners; the method falls back to the orphan form.
    Many,
}

struct Label {
    base: String,
    occurrence: usize,
}

impl MethodIdentities {
    pub(super) fn new(abc: &Abc, names: &NameCache) -> Self {
        let method_count = abc.methods.len();
        let class_labels = build_class_labels(abc, names);
        let script_labels = build_script_labels(abc, names);
        let anchors = collect_anchors(abc, names, &script_labels, &class_labels);

        let mut ids: Vec<Option<Identity>> = (0..method_count).map(|_| None).collect();
        for (&method, anchor) in &anchors {
            if let Anchor::One(text) = anchor {
                ids[method] = Some(Identity::Named(text.clone()));
            }
        }

        // Collect `newfunction` edges from every body reachable from an anchor. Conflicting-owner
        // methods are not traversed further: they cannot supply a stable outer identity, and their
        // own children would only gain one by falling back, which the orphan form already covers.
        // All bodies are decoded here, before any identity is derived from a closure path, so
        // resolution is independent of traversal order.
        let (edges, parents) = collect_closure_edges(abc, method_count, &anchors);

        // Resolve closure identities only along unique-parent chains that start at an anchor.
        // Unreachable methods, and cycles of mutual `newfunction` references with no anchored
        // entry, stay unresolved and take the orphan form.
        resolve_closures(&mut ids, &anchors, &edges, &parents);
        fill_orphan_identities(abc, names, &mut ids);
        Self { ids }
    }

    /// The identity assigned to `idx`, or `None` when `idx` is not a method of this ABC.
    pub(super) fn get(&self, idx: usize) -> Option<&str> {
        match self.ids.get(idx)?.as_ref()? {
            Identity::Named(name) => Some(name),
            Identity::Closure { text, .. } => Some(text.get_or_init(|| {
                let mut path = Vec::new();
                let mut cursor = idx;
                loop {
                    match self.ids[cursor].as_ref().expect("resolved closure parent") {
                        Identity::Named(anchor) => {
                            let mut name = anchor.clone();
                            for index in path.into_iter().rev() {
                                write!(name, "|fn#{index}").unwrap();
                            }
                            break name;
                        }
                        Identity::Closure {
                            parent, ordinal, ..
                        } => {
                            path.push(*ordinal);
                            cursor = *parent;
                        }
                    }
                }
            })),
        }
    }
}

/// Labels for every class record, numbered by definition order so duplicate names stay distinct.
fn build_class_labels(abc: &Abc, names: &NameCache) -> Vec<Label> {
    let class_count = abc.instances.len().max(abc.classes.len());
    let mut seen: HashMap<String, usize> = HashMap::new();
    (0..class_count)
        .map(|class| {
            let base = abc.instances.get(class).map_or_else(
                || "@class".to_owned(),
                |inst| names.multiname(abc, inst.name, true),
            );
            next_label(base, &mut seen)
        })
        .collect()
}

/// Labels for every script: its first `Class` trait's QName, else the first trait's, else the
/// initializer's name, else `@script`.
fn build_script_labels(abc: &Abc, names: &NameCache) -> Vec<Label> {
    let mut seen: HashMap<String, usize> = HashMap::new();
    abc.scripts
        .iter()
        .map(|script| {
            let base = script
                .traits
                .iter()
                .filter(|t| matches!(t.data, TraitData::Class { .. }))
                .map(|t| names.multiname(abc, t.name, true))
                .min()
                .or_else(|| {
                    script
                        .traits
                        .iter()
                        .map(|t| names.multiname(abc, t.name, true))
                        .min()
                })
                .unwrap_or_else(|| {
                    abc.methods
                        .get(script.init)
                        .filter(|m| m.name != 0)
                        .map_or_else(|| "@script".to_owned(), |m| super::string_text(abc, m.name))
                });
            next_label(base, &mut seen)
        })
        .collect()
}

/// One anchor per method-bearing trait, plus an anchor for every script/class initializer.
fn collect_anchors(
    abc: &Abc,
    names: &NameCache,
    script_labels: &[Label],
    class_labels: &[Label],
) -> FxHashMap<usize, Anchor> {
    let method_count = abc.methods.len();
    let mut anchors: FxHashMap<usize, Anchor> = FxHashMap::default();

    for (script, label) in abc.scripts.iter().zip(script_labels) {
        record_anchor(
            &mut anchors,
            method_count,
            script.init,
            format!("script|{}|init", label_field(label)),
        );
        record_trait_anchors(
            abc,
            names,
            &script.traits,
            method_count,
            &format!("script|{}", label_field(label)),
            &mut anchors,
        );
    }

    for (class, label) in class_labels.iter().enumerate() {
        if let Some(instance) = abc.instances.get(class) {
            record_anchor(
                &mut anchors,
                method_count,
                instance.iinit,
                format!("class|{}|iinit", label_field(label)),
            );
            record_trait_anchors(
                abc,
                names,
                &instance.traits,
                method_count,
                &format!("class|{}", label_field(label)),
                &mut anchors,
            );
        }
        if let Some(class_info) = abc.classes.get(class) {
            record_anchor(
                &mut anchors,
                method_count,
                class_info.cinit,
                format!("class|{}|cinit", label_field(label)),
            );
            record_trait_anchors(
                abc,
                names,
                &class_info.traits,
                method_count,
                &format!("class|{}|static", label_field(label)),
                &mut anchors,
            );
        }
    }
    anchors
}

/// One anchor per method-bearing trait of one scope (`script|<label>`, `class|<label>`, or
/// `class|<label>|static`), numbering owners that repeat inside the same scope.
fn record_trait_anchors(
    abc: &Abc,
    names: &NameCache,
    traits: &[Trait],
    method_count: usize,
    scope: &str,
    anchors: &mut FxHashMap<usize, Anchor>,
) {
    let mut owner_dups: HashMap<(u8, String), usize> = HashMap::new();
    for t in traits {
        let Some(method) = t.method() else {
            continue;
        };
        let qname = names.multiname(abc, t.name, true);
        let occurrence = next_occurrence(&mut owner_dups, (t.kind(), qname.clone()));
        record_anchor(
            anchors,
            method_count,
            method,
            format!(
                "{}|{}|{}{}",
                scope,
                t.kind_name(),
                escaped(&qname),
                duplicate_field(occurrence)
            ),
        );
    }
}

/// `newfunction` edges of one method body: the child method index plus the ordinal of the
/// instruction among that body's `newfunction`s.
type ClosureEdges = FxHashMap<usize, Vec<(usize, usize)>>;

/// Every `newfunction` edge reachable from an anchored method, with the parent-reference count
/// of each child used to detect chains with more than one owner.
fn collect_closure_edges(
    abc: &Abc,
    method_count: usize,
    anchors: &FxHashMap<usize, Anchor>,
) -> (ClosureEdges, Vec<usize>) {
    let mut edges: ClosureEdges = FxHashMap::default();
    let mut parents = vec![0usize; method_count];
    let mut scanned = vec![false; method_count];
    let mut stack = anchored_methods(anchors);
    let mut seen_children: FxHashSet<usize> = FxHashSet::default();

    while let Some(parent) = stack.pop() {
        if std::mem::replace(&mut scanned[parent], true) {
            continue;
        }
        let Some(body) = abc.body(parent) else {
            continue;
        };
        let disassembly = decode_body(abc, body);
        seen_children.clear();
        let child_edges = scan_newfunction_edges(&disassembly, method_count, &mut seen_children);
        for &(child, _) in &child_edges {
            parents[child] += 1;
            if !scanned[child] && !matches!(anchors.get(&child), Some(Anchor::Many)) {
                stack.push(child);
            }
        }
        if !child_edges.is_empty() {
            edges.insert(parent, child_edges);
        }
    }
    (edges, parents)
}

/// The `newfunction` (`0x40`) targets of one body, in instruction order, paired with the
/// ordinal of that instruction among the body's `newfunction`s.
fn scan_newfunction_edges(
    disassembly: &Disassembly,
    method_count: usize,
    seen_children: &mut FxHashSet<usize>,
) -> Vec<(usize, usize)> {
    let mut edges = Vec::new();
    let mut ordinal = 0usize;
    for item in &disassembly.items {
        let Some(ins) = item.as_instruction() else {
            continue;
        };
        if ins.code != NEWFUNCTION {
            continue;
        }
        let position = ordinal;
        ordinal += 1;
        let Some(&raw_child) = ins.operands.first() else {
            continue;
        };
        let Ok(child) = usize::try_from(raw_child) else {
            continue;
        };
        if child >= method_count || !seen_children.insert(child) {
            continue;
        }
        edges.push((child, position));
    }
    edges
}

/// Methods that own exactly one structural anchor and may therefore root a closure subtree.
fn anchored_methods(anchors: &FxHashMap<usize, Anchor>) -> Vec<usize> {
    anchors
        .iter()
        .filter(|(_, anchor)| matches!(anchor, Anchor::One(_)))
        .map(|(&method, _)| method)
        .collect()
}

/// Give every `newfunction` target a closure identity when its parent chain is unambiguous.
fn resolve_closures(
    ids: &mut [Option<Identity>],
    anchors: &FxHashMap<usize, Anchor>,
    edges: &ClosureEdges,
    parents: &[usize],
) {
    let mut pending = anchored_methods(anchors);
    while let Some(parent) = pending.pop() {
        let Some(parent_edges) = edges.get(&parent) else {
            continue;
        };
        for &(child, ordinal) in parent_edges {
            if ids[child].is_some()
                || parents[child] != 1
                || matches!(anchors.get(&child), Some(Anchor::Many))
            {
                continue;
            }
            ids[child] = Some(Identity::Closure {
                parent,
                ordinal,
                text: OnceLock::new(),
            });
            pending.push(child);
        }
    }
}

/// Methods without an unambiguous owner fall back to their canonical signature plus an
/// occurrence ordinal among methods sharing that signature.
fn fill_orphan_identities(abc: &Abc, names: &NameCache, ids: &mut [Option<Identity>]) {
    let mut signature_occurrences: HashMap<String, usize> = HashMap::new();
    for (method, identity) in ids.iter_mut().enumerate() {
        if identity.is_some() {
            continue;
        }
        let signature =
            crate::diff::index::scripts::method_signature(abc, names, method, false);
        let occurrence = {
            let counter = signature_occurrences.entry(signature.clone()).or_insert(0);
            *counter += 1;
            *counter
        };
        *identity = Some(Identity::Named(format!(
            "orphan|{}|#{occurrence}",
            escaped(&signature)
        )));
    }
}

fn next_label(base: String, seen: &mut HashMap<String, usize>) -> Label {
    let occurrence = {
        let counter = seen.entry(base.clone()).or_insert(0);
        *counter += 1;
        *counter
    };
    Label { base, occurrence }
}

fn next_occurrence(dups: &mut HashMap<(u8, String), usize>, key: (u8, String)) -> usize {
    let counter = dups.entry(key).or_insert(0);
    *counter += 1;
    *counter
}

fn record_anchor(
    anchors: &mut FxHashMap<usize, Anchor>,
    method_count: usize,
    method: usize,
    text: String,
) {
    if method >= method_count {
        return;
    }
    match anchors.get_mut(&method) {
        Some(Anchor::One(existing)) if existing == &text => {}
        Some(slot) => *slot = Anchor::Many,
        None => {
            anchors.insert(method, Anchor::One(text));
        }
    }
}

fn escaped(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '|' => out.push_str("\\|"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c => out.push(c),
        }
    }
    out
}

fn label_field(label: &Label) -> String {
    if label.occurrence > 1 {
        format!("{}|#{}", escaped(&label.base), label.occurrence)
    } else {
        escaped(&label.base)
    }
}

fn duplicate_field(occurrence: usize) -> String {
    if occurrence > 1 {
        format!("|#{}", occurrence)
    } else {
        String::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abc::ns_kind;
    use crate::abc::pool;
    use crate::abc::{Class, Instance, MethodBody, MethodInfo, Script, Trait};

    fn add_method(abc: &mut Abc, code: Vec<u8>) -> usize {
        let method = abc.methods.len();
        abc.methods.push(MethodInfo {
            param_types: Vec::new(),
            return_type: 0,
            name: 0,
            flags: 0,
            optional: Vec::new(),
            param_names: Vec::new(),
        });
        let body = abc.bodies.len();
        abc.bodies.push(MethodBody {
            method,
            max_stack: 2,
            max_regs: 1,
            init_scope_depth: 0,
            max_scope_depth: 1,
            code,
            exceptions: Vec::new(),
            traits: Vec::new(),
        });
        abc.body_of.push(Some(body));
        method
    }

    fn method_trait(name: usize, method: usize) -> Trait {
        Trait {
            name,
            attrs: 0,
            data: TraitData::Method { disp_id: 1, method },
            metadata: Vec::new(),
        }
    }

    fn function_trait(name: usize, method: usize) -> Trait {
        Trait {
            name,
            attrs: 0,
            data: TraitData::Function { slot_id: 1, method },
            metadata: Vec::new(),
        }
    }

    fn class_trait(name: usize, class: usize) -> Trait {
        Trait {
            name,
            attrs: 0,
            data: TraitData::Class { slot_id: 1, class },
            metadata: Vec::new(),
        }
    }

    fn qname(abc: &mut Abc, name: &str) -> usize {
        let pkg = pool::ns(abc, ns_kind::PACKAGE, "");
        pool::qname(abc, pkg, name)
    }

    #[test]
    fn script_and_class_anchors_use_canonical_qnames() {
        let mut abc = Abc::empty();
        let init = add_method(&mut abc, vec![0x47]);
        let cinit = add_method(&mut abc, vec![0x47]);
        let iinit = add_method(&mut abc, vec![0x47]);
        let inst_method = add_method(&mut abc, vec![0x47]);
        let static_method = add_method(&mut abc, vec![0x47]);

        let class_name = qname(&mut abc, "Foo");
        let inst_name = qname(&mut abc, "bar");
        let static_name = qname(&mut abc, "baz");

        abc.instances.push(Instance {
            name: class_name,
            super_name: 0,
            flags: 0,
            protected_ns: 0,
            interfaces: Vec::new(),
            iinit,
            traits: vec![method_trait(inst_name, inst_method)],
        });
        abc.classes.push(Class {
            cinit,
            traits: vec![method_trait(static_name, static_method)],
        });
        abc.scripts.push(Script {
            init,
            traits: vec![class_trait(class_name, 0)],
        });

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let class = names.multiname(&abc, class_name, true);
        let inst = names.multiname(&abc, inst_name, true);
        let stat = names.multiname(&abc, static_name, true);
        assert!(
            !class.contains('|'),
            "canonical QName never contains a raw field separator"
        );

        assert_eq!(ids.get(init), Some(format!("script|{class}|init").as_str()));
        assert_eq!(
            ids.get(cinit),
            Some(format!("class|{class}|cinit").as_str())
        );
        assert_eq!(
            ids.get(iinit),
            Some(format!("class|{class}|iinit").as_str())
        );
        assert_eq!(
            ids.get(inst_method),
            Some(format!("class|{class}|method|{inst}").as_str())
        );
        assert_eq!(
            ids.get(static_method),
            Some(format!("class|{class}|static|method|{stat}").as_str())
        );
    }

    #[test]
    fn newfunction_closures_use_lexical_order_and_outer_identity() {
        let mut abc = Abc::empty();
        // root: newfunction 1; newfunction 2; returnvoid
        let root = add_method(&mut abc, vec![0x40, 0x01, 0x40, 0x02, 0x47]);
        let first = add_method(&mut abc, vec![0x47]);
        let second = add_method(&mut abc, vec![0x47]);
        let init = add_method(&mut abc, vec![0x47]);

        let name = qname(&mut abc, "f");
        abc.scripts.push(Script {
            init,
            traits: vec![function_trait(name, root)],
        });

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let qname_text = names.multiname(&abc, name, true);
        let anchor = format!("script|{qname_text}|function|{qname_text}");

        assert_eq!(ids.get(root), Some(anchor.as_str()));
        assert_eq!(ids.get(first), Some(format!("{anchor}|fn#0").as_str()));
        assert_eq!(ids.get(second), Some(format!("{anchor}|fn#1").as_str()));
    }

    #[test]
    fn nested_closures_append_segments() {
        let mut abc = Abc::empty();
        let root = add_method(&mut abc, vec![0x40, 0x01, 0x47]);
        // child: newfunction 2; returnvoid, typed to 1 so it creates the grandchild.
        let child = add_method(&mut abc, vec![0x40, 0x02, 0x47]);
        let grandchild = add_method(&mut abc, vec![0x47]);
        let init = add_method(&mut abc, vec![0x47]);

        let name = qname(&mut abc, "f");
        abc.scripts.push(Script {
            init,
            traits: vec![function_trait(name, root)],
        });

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let anchor = format!(
            "script|{}|function|{}",
            names.multiname(&abc, name, true),
            names.multiname(&abc, name, true)
        );
        assert_eq!(ids.get(child), Some(format!("{anchor}|fn#0").as_str()));
        assert_eq!(
            ids.get(grandchild),
            Some(format!("{anchor}|fn#0|fn#0").as_str())
        );
    }

    #[test]
    fn a_method_with_several_closure_parents_uses_the_orphan_form() {
        let mut abc = Abc::empty();
        let left = add_method(&mut abc, vec![0x40, 0x02, 0x47]);
        let right = add_method(&mut abc, vec![0x40, 0x02, 0x47]);
        let shared = add_method(&mut abc, vec![0x47]);
        let init = add_method(&mut abc, vec![0x47]);

        let left_name = qname(&mut abc, "left");
        let right_name = qname(&mut abc, "right");
        abc.scripts.push(Script {
            init,
            traits: vec![
                function_trait(left_name, left),
                function_trait(right_name, right),
            ],
        });

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let signature = crate::diff::index::scripts::method_signature(&abc, &names, shared, false);
        assert_eq!(
            ids.get(shared),
            Some(format!("orphan|{}|#1", escaped(&signature)).as_str())
        );
    }

    #[test]
    fn duplicate_trait_owners_get_stable_ordinals() {
        let mut abc = Abc::empty();
        let init = add_method(&mut abc, vec![0x47]);
        let first = add_method(&mut abc, vec![0x47]);
        let second = add_method(&mut abc, vec![0x47]);

        let name = qname(&mut abc, "same");
        abc.scripts.push(Script {
            init,
            traits: vec![method_trait(name, first), method_trait(name, second)],
        });

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let qname_text = names.multiname(&abc, name, true);
        assert_eq!(
            ids.get(first),
            Some(format!("script|{qname_text}|method|{qname_text}").as_str())
        );
        assert_eq!(
            ids.get(second),
            Some(format!("script|{qname_text}|method|{qname_text}|#2").as_str())
        );
    }

    #[test]
    fn ownerless_methods_fall_back_to_signature_and_ordinal() {
        let mut abc = Abc::empty();
        let first = add_method(&mut abc, vec![0x47]);
        let second = add_method(&mut abc, vec![0x47]);

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let signature = crate::diff::index::scripts::method_signature(&abc, &names, first, false);
        assert_eq!(
            ids.get(first),
            Some(format!("orphan|{}|#1", escaped(&signature)).as_str())
        );
        assert_eq!(
            ids.get(second),
            Some(format!("orphan|{}|#2", escaped(&signature)).as_str())
        );
        assert_eq!(ids.get(2), None);
    }

    #[test]
    fn closure_cycles_terminate() {
        let mut abc = Abc::empty();
        // root -> child, child -> root
        let root = add_method(&mut abc, vec![0x40, 0x01, 0x47]);
        let child = add_method(&mut abc, vec![0x40, 0x00, 0x47]);
        let init = add_method(&mut abc, vec![0x47]);

        let name = qname(&mut abc, "f");
        abc.scripts.push(Script {
            init,
            traits: vec![function_trait(name, root)],
        });

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let anchor = format!(
            "script|{}|function|{}",
            names.multiname(&abc, name, true),
            names.multiname(&abc, name, true)
        );
        assert_eq!(ids.get(root), Some(anchor.as_str()));
        assert_eq!(ids.get(child), Some(format!("{anchor}|fn#0").as_str()));
    }

    #[test]
    fn ownerless_closure_cycle_falls_back_without_hanging() {
        let mut abc = Abc::empty();
        // No script: two methods that only create each other.
        let first = add_method(&mut abc, vec![0x40, 0x01, 0x47]);
        let second = add_method(&mut abc, vec![0x40, 0x00, 0x47]);

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        assert!(ids.get(first).is_some_and(|s| s.starts_with("orphan|")));
        assert!(ids.get(second).is_some_and(|s| s.starts_with("orphan|")));
    }

    #[test]
    fn duplicate_class_names_get_occurrence_suffixes() {
        let mut abc = Abc::empty();
        let init_a = add_method(&mut abc, vec![0x47]);
        let init_b = add_method(&mut abc, vec![0x47]);
        let name_a = qname(&mut abc, "Dup");
        let name_b = qname(&mut abc, "Dup");

        for (init, name) in [(init_a, name_a), (init_b, name_b)] {
            abc.scripts.push(Script {
                init,
                traits: vec![class_trait(name, 0)],
            });
        }

        let names = abc.build_name_cache(false);
        let ids = MethodIdentities::new(&abc, &names);
        let label = names.multiname(&abc, name_a, true);
        assert_eq!(
            ids.get(init_a),
            Some(format!("script|{label}|init").as_str())
        );
        assert_eq!(
            ids.get(init_b),
            Some(format!("script|{label}|#2|init").as_str())
        );
    }

    #[test]
    fn textual_fields_escape_the_separator() {
        assert_eq!(escaped("a|b\\c\nd"), "a\\|b\\\\c\\nd");
    }
}
