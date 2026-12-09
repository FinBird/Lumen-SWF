//! Owned source projections of the decompiler's method and action-block ASTs.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::ControlFlow;
use std::panic::{catch_unwind, AssertUnwindSafe};

use rustc_hash::FxHashMap;

use crate::abc::decomp::ctx::{Config, Ctx, LocalData};
use crate::abc::decomp::inspection::{BodyState, ClosureState, Owner};
use crate::abc::decomp::item::{self, AVal, It, K};
use crate::abc::decomp::method::{self, ClosureRecord, Converted, MethodReq};
use crate::abc::decomp::script::{DeclarationInitializer, PackAst, ProbeIdents};
use crate::abc::decomp::{print, writer::Writer};
use crate::abc::{method_flags, ns_kind, Abc, Multiname};
use crate::action::decomp::uninit::Uninitialized;
use crate::action::scripts::{Kind, Source};
use crate::action::ActionList;

use super::DiffOptions;

pub(super) struct AstBody {
    pub state: BodyState,
    pub lines: Vec<String>,
    pub normalized: Vec<String>,
}

pub(super) fn as3_bodies(
    ast: PackAst<'_>,
    strict: bool,
    targets: Option<&[Owner]>,
) -> Vec<(Owner, AstBody)> {
    let declarations: Vec<_> = ast.declaration_initializers().collect();
    let all_closures = ast.closures();
    let mut closures = BTreeMap::new();
    for (closure, state) in ast.closure_states() {
        let degraded = match state {
            ClosureState::Ok => continue,
            ClosureState::PrintPanic => BodyState::PrintPanic,
            ClosureState::DecoderRecovered => BodyState::DecoderRecovered,
            ClosureState::CfgFallbackEmpty => BodyState::CfgFallbackEmpty,
            ClosureState::Failed { timeout } => BodyState::Failed { timeout },
        };
        let current = closures.entry((closure.root_occurrence, closure.root)).or_insert(degraded);
        if degraded == BodyState::PrintPanic {
            *current = degraded;
        }
    }
    ast.body_states()
        .filter(|(instance, _)| targets.is_none_or(|t| t.contains(&instance.owner)))
        .map(|(instance, state)| {
            let owner = &instance.owner;
            let mut req = MethodReq::new(instance.method);
            let (script, class, is_static, initializer) = match owner {
                Owner::Script { script } => (*script, -1, false, true),
                Owner::ClassInit { script, class } => (*script, *class as i32, true, true),
                Owner::InstanceInit { script, class } => (*script, *class as i32, false, true),
                Owner::Trait(t) => (t.script, t.class, t.is_static, false),
                Owner::Partial { script, class, .. } => (*script, *class, false, false),
            };
            req.script_index = script as i32;
            req.class_index = class;
            req.is_static = is_static;
            let mut extracted: Vec<_> = declarations
                .iter()
                .filter(|d| {
                    initializer
                        && d.method == instance.method
                        && (d.script, d.class, d.is_static) == (script, class, is_static)
                })
                .collect();
            let ctx_opt = ast.ctx();
            extracted.sort_by(|a, b| {
                let ka = ctx_opt
                    .map(|ctx| decl_qualified_key(ctx.abc, a, strict))
                    .unwrap_or_else(|| a.name.raw());
                let kb = ctx_opt
                    .map(|ctx| decl_qualified_key(ctx.abc, b, strict))
                    .unwrap_or_else(|| b.name.raw());
                (ka, a.is_static, a.extraction).cmp(&(kb, b.is_static, b.extraction))
            });
            let state = if state == BodyState::Ok {
                closures
                    .get(&(Some(instance.id), instance.method))
                    .or_else(|| closures.get(&(None, instance.method)))
                    .copied()
                    .unwrap_or(state)
            } else {
                state
            };
            let body = match (ctx_opt, instance.ok()) {
                (Some(ctx), Some(conv)) if state != BodyState::PrintPanic => {
                    let instance_closures: Vec<&ClosureRecord> = all_closures
                        .iter()
                        .filter(|c| {
                            c.root_occurrence == Some(instance.id)
                                || (c.root_occurrence.is_none() && c.root == instance.method)
                        })
                        .collect();
                    project_as3(ctx, &req, conv, &extracted, &instance_closures, state, strict)
                }
                _ => unavailable(state),
            };
            (owner.clone(), body)
        })
        .collect()
}

fn decl_qualified_key(abc: &Abc, d: &DeclarationInitializer<'_>, strict: bool) -> String {
    if let Owner::Trait(t) = d.owner {
        let trait_opt = if t.class >= 0 {
            let ci = t.class as usize;
            if t.is_static {
                abc.classes.get(ci).and_then(|c| c.traits.get(t.ordinal))
            } else {
                abc.instances.get(ci).and_then(|i| i.traits.get(t.ordinal))
            }
        } else {
            abc.scripts.get(t.script).and_then(|s| s.traits.get(t.ordinal))
        };
        if let Some(tr) = trait_opt {
            return canonical_multiname_key(abc, tr.name, strict);
        }
    }
    canonicalize_dotted_str(&d.name.raw(), strict)
}

fn canonical_multiname_key(abc: &Abc, mn: usize, strict: bool) -> String {
    if strict {
        return abc.multiname_pcode(mn);
    }
    if let Some(Multiname::QName { ns, name, .. }) = abc.constants.multinames.get(mn) {
        if let Some(ns_rec) = abc.constants.namespaces.get(*ns) {
            if ns_rec.kind == ns_kind::PRIVATE {
                let s = canonicalize_file_private(abc.str(ns_rec.name));
                return format!("PrivateNamespace({s})::{}", abc.str(*name));
            }
        }
    }
    abc.multiname_pcode(mn)
}

fn canonicalize_file_private(s: &str) -> String {
    if let Some((stem, digits)) = s.rsplit_once('$') {
        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
            return format!("{stem}$priv");
        }
    }
    s.to_owned()
}

fn canonicalize_dotted_str(s: &str, strict: bool) -> String {
    if strict {
        return s.to_owned();
    }
    if let Some((head, tail)) = s.rsplit_once('.') {
        let c = canonicalize_file_private(head);
        if c != head {
            return format!("{c}.{tail}");
        }
    }
    s.to_owned()
}

fn unavailable(state: BodyState) -> AstBody {
    let lines = if state == BodyState::PrintPanic {
        vec!["// ActionScript printing failed".into()]
    } else {
        Vec::new()
    };
    AstBody {
        state,
        normalized: lines.clone(),
        lines,
    }
}

fn project_as3(
    ctx: &Ctx<'_>,
    req: &MethodReq<'_>,
    conv: &Converted,
    extracted: &[&DeclarationInitializer<'_>],
    instance_closures: &[&ClosureRecord],
    state: BodyState,
    strict: bool,
) -> AstBody {
    let result = catch_unwind(AssertUnwindSafe(|| {
        let (lines, names) = {
            let _pool = ProbeIdents::new(&ctx.ids);
            let lines = print_body(ctx, req, conv, extracted, true);
            (lines, ctx.ids.renamed())
        };
        if strict || state != BodyState::Ok {
            return AstBody {
                state,
                normalized: lines.clone(),
                lines,
            };
        }
        let canonical = Converted {
            items: conv.items.clone(),
            local_reg_names: as3_registers(ctx, req.method, conv, extracted),
        };
        let _pool = ProbeIdents::new(&ctx.ids);
        // The printer sees unique markers for allocated obfuscated names. Only those markers
        // are replaced below, so a real identifier with the same visible stem stays distinct.
        let markers: Vec<_> = names
            .into_iter()
            .enumerate()
            .map(|(n, (name, _))| (name, format!("__lumen_diff_ident_{n}__")))
            .collect();
        ctx.ids.restore(markers.clone());
        let normalized = {
            let _rec_guard = method::canonical_recursive_refs();
            print_body(ctx, req, &canonical, extracted, false)
        };
        let closure_maps = build_closure_reg_maps(ctx, instance_closures);
        let markers: BTreeSet<_> = markers.into_iter().map(|(_, marker)| marker).collect();
        if markers.is_empty() && closure_maps.iter().all(HashMap::is_empty) {
            return AstBody { state, lines, normalized };
        }
        let mut seen = BTreeMap::new();
        let normalized = rewrite_identifiers_scoped(
            normalized,
            false,
            &closure_maps,
            |word, scope_map| {
                if markers.contains(word) {
                    let next = seen.len();
                    return Some(
                        seen.entry(word.to_owned())
                            .or_insert_with(|| format!("ident{next}"))
                            .clone(),
                    );
                }
                scope_map.and_then(|m| m.get(word).cloned())
            },
        );
        AstBody { state, lines, normalized }
    }));
    result.unwrap_or_else(|_| unavailable(BodyState::PrintPanic))
}

fn build_closure_reg_maps(ctx: &Ctx<'_>, records: &[&ClosureRecord]) -> Vec<HashMap<String, String>> {
    if records.is_empty() {
        return Vec::new();
    }
    let id_set: HashSet<usize> = records.iter().map(|r| r.id).collect();
    let mut children: FxHashMap<Option<usize>, Vec<usize>> = FxHashMap::default();
    for (idx, r) in records.iter().enumerate() {
        let parent = r.parent.filter(|pid| id_set.contains(pid));
        children.entry(parent).or_default().push(idx);
    }
    let mut preorder = Vec::with_capacity(records.len());
    fn visit(
        parent: Option<usize>,
        children: &FxHashMap<Option<usize>, Vec<usize>>,
        records: &[&ClosureRecord],
        out: &mut Vec<HashMap<String, String>>,
        ctx: &Ctx<'_>,
    ) {
        let Some(list) = children.get(&parent) else {
            return;
        };
        for &idx in list {
            let r = records[idx];
            let map = match &r.result {
                Ok(conv) => closure_reg_name_map(ctx, r.method, conv),
                Err(_) => HashMap::default(),
            };
            out.push(map);
            visit(Some(r.id), children, records, out, ctx);
        }
    }
    visit(None, &children, records, &mut preorder, ctx);
    preorder
}

fn closure_reg_name_map(ctx: &Ctx<'_>, method: usize, conv: &Converted) -> HashMap<String, String> {
    let mut map = HashMap::default();
    let Some(mi) = ctx.abc.methods.get(method) else {
        return map;
    };
    let fixed = mi.param_types.len() as i32
        + i32::from(mi.flags & (method_flags::NEED_ARGUMENTS | method_flags::NEED_REST) != 0);
    let mut seen = BTreeSet::new();
    let items = conv.items.borrow();
    walk_as3(items.iter(), &mut |node| {
        let reg = match node.borrow().k {
            K::LocalReg { reg, .. }
            | K::SetLocal { reg, .. }
            | K::IncLocal { reg, .. }
            | K::DecLocal { reg, .. }
            | K::StoreNewActivation { reg }
                if reg > fixed =>
            {
                reg
            }
            _ => return,
        };
        if seen.insert(reg) {
            let canonical = format!("local{}", seen.len() - 1);
            let printed = match conv.local_reg_names.get(&reg) {
                Some(n) => ctx.ids.print(n),
                None => ctx.cfg.reg_name(reg),
            };
            if !printed.is_empty() && printed != canonical {
                map.insert(printed, canonical);
            }
        }
    });
    map
}

fn print_body(
    ctx: &Ctx<'_>,
    req: &MethodReq<'_>,
    conv: &Converted,
    extracted: &[&DeclarationInitializer<'_>],
    strict: bool,
) -> Vec<String> {
    let mut w = Writer::new();
    if !extracted.is_empty() {
        let mut ld = LocalData::new(ctx);
        ld.local_reg_names = conv.local_reg_names.clone();
        ld.seen_methods.insert(req.method);
        ld.call_stack.clone_from(&req.call_stack);
        ld.class_index = req.class_index;
        for declaration in extracted {
            let name = canonicalize_dotted_str(&declaration.name.raw(), strict);
            w.append(&name).append(" = ");
            print::ts(declaration.value, &mut w, &ld);
            w.append(";").new_line();
        }
    }
    method::to_source(ctx, req, conv, &HashSet::new(), req.class_index, &mut w);
    w.finish().lines().map(str::to_owned).collect()
}

fn as3_registers(
    ctx: &Ctx<'_>,
    method: usize,
    conv: &Converted,
    extracted: &[&DeclarationInitializer<'_>],
) -> HashMap<i32, String> {
    let method_info = &ctx.abc.methods[method];
    let fixed = method_info.param_types.len() as i32
        + i32::from(method_info.flags & (method_flags::NEED_ARGUMENTS | method_flags::NEED_REST) != 0);
    let mut names = conv.local_reg_names.clone();
    let mut seen = BTreeSet::new();
    let mut rename = |node: &It| match node.borrow().k {
        K::LocalReg { reg, .. }
        | K::SetLocal { reg, .. }
        | K::IncLocal { reg, .. }
        | K::DecLocal { reg, .. }
        | K::StoreNewActivation { reg }
            if reg > fixed && seen.insert(reg) =>
        {
            names.insert(reg, format!("local{}", seen.len() - 1));
        }
        _ => {}
    };
    let items = conv.items.borrow();
    walk_as3(extracted.iter().map(|d| d.value).chain(items.iter()), &mut rename);
    names
}

// AST children can be shared and can contain back references. Addresses are only used for
// visited membership. Child order determines the first appearance of a register.
fn walk_as3<'a>(roots: impl IntoIterator<Item = &'a It>, visit: &mut impl FnMut(&It)) {
    let mut pending: Vec<_> = roots.into_iter().cloned().collect();
    pending.reverse();
    let mut seen = BTreeSet::new();
    while let Some(node) = pending.pop() {
        if seen.insert(std::rc::Rc::as_ptr(&node)) {
            visit(&node);
            let mut kids = item::children(&node, false);
            match &node.borrow().k {
                K::NextName { local_reg: Some(lr), .. }
                | K::NextValue { local_reg: Some(lr), .. } => {
                    kids.push(lr.clone());
                }
                K::GetDescendants { mn, .. } => {
                    kids.push(mn.clone());
                }
                _ => {}
            }
            pending.extend(kids.into_iter().rev());
        }
    }
}

pub(super) fn as2_body(actions: &ActionList, source: &Source, uninit: &Uninitialized, opts: &DiffOptions) -> AstBody {
    let out = crate::action::decomp::actions_to_source_with_ast_cfg(
        actions,
        source.kind == Kind::DoInitAction,
        source.header.as_deref(),
        "",
        uninit,
        opts.deobfuscate,
        &|_| {},
        |items| {
            let cfg = Config::default();
            if opts.strict {
                return ControlFlow::Continue((HashMap::default(), Vec::new()));
            }
            let (root_map, fn_maps) = collect_as2_scopes(items, &cfg);
            ControlFlow::Continue((root_map, fn_maps))
        },
    );
    let text = out.source.unwrap_or_default();
    let state = match &out.ast {
        Some(_) if text.lines().any(|line| line.trim() == "* Error type: Exception") => BodyState::PrintPanic,
        Some(_) => BodyState::Ok,
        None => BodyState::Failed {
            timeout: text.contains("Not decompiled due to timeout"),
        },
    };
    let lines: Vec<_> = text.lines().map(str::to_owned).collect();
    let normalized = match out.ast {
        Some((root_map, fn_maps))
            if !root_map.is_empty() || fn_maps.iter().any(|m| !m.is_empty()) =>
        {
            rewrite_as2_scoped(lines.clone(), &root_map, &fn_maps)
        }
        _ => lines.clone(),
    };
    AstBody { state, lines, normalized }
}

fn collect_as2_scopes(
    items: &[It],
    cfg: &Config,
) -> (HashMap<String, String>, Vec<HashMap<String, String>>) {
    let mut root_map = HashMap::default();
    let mut fn_maps = Vec::new();
    let mut seen = BTreeSet::new();

    fn walk_scope(
        roots: &[It],
        cfg: &Config,
        map: &mut HashMap<String, String>,
        fn_maps: &mut Vec<HashMap<String, String>>,
        seen: &mut BTreeSet<*const std::cell::RefCell<item::Item>>,
    ) {
        let mut pending: Vec<It> = roots.iter().cloned().rev().collect();
        while let Some(node) = pending.pop() {
            if !seen.insert(std::rc::Rc::as_ptr(&node)) {
                continue;
            }
            let b = node.borrow();
            if let K::AFunction(f) = &b.k {
                let mut child_map = HashMap::default();
                for (p, pname) in f.params.iter().enumerate() {
                    if pname.is_empty() {
                        let reg = match &f.param_registers {
                            Some(r) => r[p],
                            None => f.reg_start + p as i32,
                        };
                        let next = child_map.len();
                        child_map
                            .entry(cfg.reg_name(reg))
                            .or_insert_with(|| format!("local{next}"));
                    }
                }
                let child_actions: Vec<It> = f.actions.borrow().clone();
                let child_idx = fn_maps.len();
                fn_maps.push(HashMap::default());
                walk_scope(&child_actions, cfg, &mut child_map, fn_maps, seen);
                fn_maps[child_idx] = child_map;
                continue;
            }
            let reg = match &b.k {
                K::AStoreReg { reg, name, .. } => Some((*reg, name)),
                K::ADirect {
                    v: AVal::Register { num, name },
                    ..
                } => Some((*num, name)),
                _ => None,
            };
            if let Some((reg, _)) = reg.filter(|(_, name)| name.as_deref().unwrap_or_default().is_empty()) {
                let next = map.len();
                map.entry(cfg.reg_name(reg))
                    .or_insert_with(|| format!("local{next}"));
            }
            if let K::AInitObject { names, values } = &b.k {
                // `print.rs` prints AInitObject entries in reverse order.
                for (n, v) in names.borrow().iter().zip(values.borrow().iter()) {
                    pending.push(v.clone());
                    pending.push(n.clone());
                }
            } else {
                pending.extend(item::children(&node, false).into_iter().rev());
            }
        }
    }

    walk_scope(items, cfg, &mut root_map, &mut fn_maps, &mut seen);
    (root_map, fn_maps)
}

fn rewrite_as2_scoped(
    lines: Vec<String>,
    root_map: &HashMap<String, String>,
    fn_maps: &[HashMap<String, String>],
) -> Vec<String> {
    let mut block_comment = false;
    let mut fn_cursor = 0usize;
    let mut scope_stack: Vec<(bool, Option<usize>)> = vec![(true, None)];
    let mut pending_fn_sig = false;

    lines
        .into_iter()
        .map(|line| {
            let mut out = String::with_capacity(line.len());
            let mut rest = line.as_str();
            let mut previous: Option<char> = None;
            while let Some(ch) = rest.chars().next() {
                if block_comment {
                    let end = rest.find("*/").map(|i| i + 2);
                    let len = end.unwrap_or(rest.len());
                    out.push_str(&rest[..len]);
                    rest = &rest[len..];
                    block_comment = end.is_none();
                } else if rest.starts_with("//") {
                    out.push_str(rest);
                    break;
                } else if rest.starts_with("/*") {
                    out.push_str("/*");
                    rest = &rest[2..];
                    block_comment = true;
                } else if matches!(ch, '\'' | '"' | '§') {
                    let mut escaped = false;
                    let len = rest
                        .char_indices()
                        .skip(1)
                        .find_map(|(i, c)| {
                            let end = !escaped && c == ch;
                            escaped = !escaped && c == '\\';
                            end.then_some(i + c.len_utf8())
                        })
                        .unwrap_or(rest.len());
                    out.push_str(&rest[..len]);
                    rest = &rest[len..];
                    previous = Some(ch);
                } else if ch == '{' {
                    if pending_fn_sig {
                        let idx = (fn_cursor < fn_maps.len()).then_some(fn_cursor);
                        fn_cursor += 1;
                        scope_stack.push((true, idx));
                        pending_fn_sig = false;
                    } else {
                        let cur = scope_stack.last().and_then(|&(_, id)| id);
                        scope_stack.push((false, cur));
                    }
                    out.push(ch);
                    rest = &rest[1..];
                    previous = Some('{');
                } else if ch == '}' {
                    if scope_stack.len() > 1 {
                        scope_stack.pop();
                    }
                    out.push(ch);
                    rest = &rest[1..];
                    previous = Some('}');
                } else if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
                    let len = rest
                        .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
                        .unwrap_or(rest.len());
                    let word = &rest[..len];
                    let after = &rest[len..];
                    if word == "function" && previous != Some('.') {
                        pending_fn_sig = true;
                        out.push_str(word);
                    } else {
                        let next_non_ws = after.trim_start().chars().next();
                        let is_obj_key = matches!(previous, Some('{') | Some(',')) && next_non_ws == Some(':');
                        if previous == Some('.') || is_obj_key {
                            out.push_str(word);
                        } else {
                            let active_map = match scope_stack.last().and_then(|&(_, id)| id) {
                                Some(idx) => fn_maps.get(idx),
                                None => Some(root_map),
                            };
                            out.push_str(
                                active_map
                                    .and_then(|m| m.get(word))
                                    .map(String::as_str)
                                    .unwrap_or(word),
                            );
                        }
                    }
                    rest = after;
                    previous = word.chars().last().or(Some(ch));
                } else {
                    if ch == ';' {
                        pending_fn_sig = false;
                    }
                    out.push(ch);
                    rest = &rest[ch.len_utf8()..];
                    if !ch.is_whitespace() {
                        previous = Some(ch);
                    }
                }
            }
            out
        })
        .collect()
}

fn rewrite_identifiers_scoped(
    lines: Vec<String>,
    local_only: bool,
    closure_maps: &[HashMap<String, String>],
    mut rename: impl FnMut(&str, Option<&HashMap<String, String>>) -> Option<String>,
) -> Vec<String> {
    let mut block_comment = false;
    let mut fn_cursor = 0usize;
    let mut scope_stack: Vec<Option<usize>> = vec![None];
    let mut pending_fn_sig = false;

    lines
        .into_iter()
        .map(|line| {
            let mut out = String::with_capacity(line.len());
            let mut rest = line.as_str();
            let mut previous: Option<char> = None;
            while let Some(ch) = rest.chars().next() {
                if block_comment {
                    let end = rest.find("*/").map(|i| i + 2);
                    let len = end.unwrap_or(rest.len());
                    out.push_str(&rest[..len]);
                    rest = &rest[len..];
                    block_comment = end.is_none();
                } else if rest.starts_with("//") {
                    out.push_str(rest);
                    break;
                } else if rest.starts_with("/*") {
                    out.push_str("/*");
                    rest = &rest[2..];
                    block_comment = true;
                } else if matches!(ch, '\'' | '"' | '§') {
                    let mut escaped = false;
                    let len = rest
                        .char_indices()
                        .skip(1)
                        .find_map(|(i, c)| {
                            let end = !escaped && c == ch;
                            escaped = !escaped && c == '\\';
                            end.then_some(i + c.len_utf8())
                        })
                        .unwrap_or(rest.len());
                    out.push_str(&rest[..len]);
                    rest = &rest[len..];
                    previous = Some(ch);
                } else if ch == '{' {
                    if pending_fn_sig {
                        let idx = (fn_cursor < closure_maps.len()).then_some(fn_cursor);
                        fn_cursor += 1;
                        scope_stack.push(idx);
                        pending_fn_sig = false;
                    } else {
                        let cur = scope_stack.last().copied().flatten();
                        scope_stack.push(cur);
                    }
                    out.push(ch);
                    rest = &rest[1..];
                    previous = Some('{');
                } else if ch == '}' {
                    if scope_stack.len() > 1 {
                        scope_stack.pop();
                    }
                    out.push(ch);
                    rest = &rest[1..];
                    previous = Some('}');
                } else if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
                    let len = rest
                        .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
                        .unwrap_or(rest.len());
                    let word = &rest[..len];
                    let after = &rest[len..];
                    if word == "function" && previous != Some('.') {
                        pending_fn_sig = true;
                        out.push_str(word);
                    } else {
                        let next_non_ws = after.trim_start().chars().next();
                        let is_obj_key = matches!(previous, Some('{') | Some(',')) && next_non_ws == Some(':');
                        if (local_only && previous == Some('.')) || (previous == Some('.') || is_obj_key) {
                            // Markers can still appear as property names (obfuscated identifiers),
                            // while closure register names must not rewrite `.prop` or `{key: ...}`.
                            if !is_obj_key && previous != Some('.') {
                                let scope_map = scope_stack.last().copied().flatten().and_then(|i| closure_maps.get(i));
                                out.push_str(rename(word, scope_map).as_deref().unwrap_or(word));
                            } else if !local_only && previous == Some('.') {
                                out.push_str(rename(word, None).as_deref().unwrap_or(word));
                            } else {
                                out.push_str(word);
                            }
                        } else {
                            let scope_map = scope_stack.last().copied().flatten().and_then(|i| closure_maps.get(i));
                            out.push_str(rename(word, scope_map).as_deref().unwrap_or(word));
                        }
                    }
                    rest = after;
                    previous = word.chars().last().or(Some(ch));
                } else {
                    if ch == ';' {
                        pending_fn_sig = false;
                    }
                    out.push(ch);
                    rest = &rest[ch.len_utf8()..];
                    if !ch.is_whitespace() {
                        previous = Some(ch);
                    }
                }
            }
            out
        })
        .collect()
}
