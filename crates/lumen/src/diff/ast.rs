//! Owned source projections of the decompiler's method and action-block ASTs.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::ControlFlow;
use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::abc::decomp::ctx::{Config, Ctx, LocalData};
use crate::abc::decomp::inspection::{BodyState, ClosureState, Owner};
use crate::abc::decomp::item::{self, AVal, It, K};
use crate::abc::decomp::method::{self, Converted, MethodReq};
use crate::abc::decomp::script::{DeclarationInitializer, PackAst, ProbeIdents};
use crate::abc::decomp::{print, writer::Writer};
use crate::abc::method_flags;
use crate::action::decomp::uninit::Uninitialized;
use crate::action::scripts::{Kind, Source};
use crate::action::ActionList;

use super::DiffOptions;

pub(super) struct AstBody {
    pub state: BodyState,
    pub lines: Vec<String>,
    pub normalized: Vec<String>,
}

pub(super) fn as3_bodies(ast: PackAst<'_>, strict: bool) -> Vec<(Owner, AstBody)> {
    let declarations: Vec<_> = ast.declaration_initializers().collect();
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
                .filter(|d| initializer && d.method == instance.method && (d.script, d.class, d.is_static) == (script, class, is_static))
                .collect();
            extracted.sort_by(|a, b| a.name.raw().cmp(&b.name.raw()));
            let state = if state == BodyState::Ok {
                closures
                    .get(&(Some(instance.id), instance.method))
                    .or_else(|| closures.get(&(None, instance.method)))
                    .copied()
                    .unwrap_or(state)
            } else {
                state
            };
            let body = match (ast.ctx(), instance.ok()) {
                (Some(ctx), Some(conv)) if state != BodyState::PrintPanic => project_as3(ctx, &req, conv, &extracted, state, strict),
                _ => unavailable(state),
            };
            (owner.clone(), body)
        })
        .collect()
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
    state: BodyState,
    strict: bool,
) -> AstBody {
    let result = catch_unwind(AssertUnwindSafe(|| {
        let (lines, names) = {
            let _pool = ProbeIdents::new(&ctx.ids);
            let lines = print_body(ctx, req, conv, extracted);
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
            local_reg_names: as3_registers(ctx, req, conv, extracted),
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
        let normalized = print_body(ctx, req, &canonical, extracted);
        let markers: BTreeSet<_> = markers.into_iter().map(|(_, marker)| marker).collect();
        let mut seen = BTreeMap::new();
        let normalized = rewrite_identifiers(normalized, false, |word| {
            if !markers.contains(word) {
                return None;
            }
            let next = seen.len();
            Some(seen.entry(word.to_owned()).or_insert_with(|| format!("ident{next}")).clone())
        });
        AstBody { state, lines, normalized }
    }));
    result.unwrap_or_else(|_| unavailable(BodyState::PrintPanic))
}

fn print_body(ctx: &Ctx<'_>, req: &MethodReq<'_>, conv: &Converted, extracted: &[&DeclarationInitializer<'_>]) -> Vec<String> {
    let mut w = Writer::new();
    if !extracted.is_empty() {
        let mut ld = LocalData::new(ctx);
        ld.local_reg_names = conv.local_reg_names.clone();
        ld.seen_methods.insert(req.method);
        ld.call_stack.clone_from(&req.call_stack);
        ld.class_index = req.class_index;
        for declaration in extracted {
            w.append(&declaration.name.raw()).append(" = ");
            print::ts(declaration.value, &mut w, &ld);
            w.append(";").new_line();
        }
    }
    method::to_source(ctx, req, conv, &HashSet::new(), req.class_index, &mut w);
    w.finish().lines().map(str::to_owned).collect()
}

fn as3_registers(ctx: &Ctx<'_>, req: &MethodReq<'_>, conv: &Converted, extracted: &[&DeclarationInitializer<'_>]) -> HashMap<i32, String> {
    let method = &ctx.abc.methods[req.method];
    let fixed = method.param_types.len() as i32 + i32::from(method.flags & (method_flags::NEED_ARGUMENTS | method_flags::NEED_REST) != 0);
    let mut names = conv.local_reg_names.clone();
    let mut seen = BTreeSet::new();
    let mut rename = |node: &It| match node.borrow().k {
        K::LocalReg { reg, .. } | K::SetLocal { reg, .. } | K::IncLocal { reg, .. } | K::DecLocal { reg, .. } if reg > fixed => {
            if seen.insert(reg) {
                names.insert(reg, format!("local{}", seen.len() - 1));
            }
        }
        _ => {}
    };
    let items = conv.items.borrow();
    walk(extracted.iter().map(|d| d.value).chain(items.iter()), &mut rename);
    names
}

// AST children can be shared and can contain back references. Addresses are only used for
// visited membership. Child order determines the first appearance of a register.
fn walk<'a>(roots: impl IntoIterator<Item = &'a It>, visit: &mut impl FnMut(&It)) {
    let mut pending: Vec<_> = roots.into_iter().cloned().collect();
    pending.reverse();
    let mut seen = BTreeSet::new();
    while let Some(node) = pending.pop() {
        if seen.insert(std::rc::Rc::as_ptr(&node)) {
            visit(&node);
            pending.extend(item::children(&node, false).into_iter().rev());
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
            let mut names = BTreeMap::new();
            let cfg = Config::default();
            if !opts.strict {
                walk(items.iter(), &mut |node| {
                    let node = node.borrow();
                    let reg = match &node.k {
                        K::AStoreReg { reg, name, .. } => Some((*reg, name)),
                        K::ADirect {
                            v: AVal::Register { num, name },
                            ..
                        } => Some((*num, name)),
                        _ => None,
                    };
                    if let Some((reg, _)) = reg.filter(|(_, name)| name.as_deref().unwrap_or_default().is_empty()) {
                        let next = names.len();
                        names.entry(cfg.reg_name(reg)).or_insert_with(|| format!("local{next}"));
                    }
                });
            }
            ControlFlow::Continue(names)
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
        Some(names) if !names.is_empty() => rewrite_identifiers(lines.clone(), true, |word| names.get(word).cloned()),
        _ => lines.clone(),
    };
    AstBody { state, lines, normalized }
}

fn rewrite_identifiers(lines: Vec<String>, local_only: bool, mut rename: impl FnMut(&str) -> Option<String>) -> Vec<String> {
    let mut block_comment = false;
    lines
        .into_iter()
        .map(|line| {
            let mut out = String::with_capacity(line.len());
            let mut rest = line.as_str();
            let mut previous = None;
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
                } else if ch.is_alphanumeric() || matches!(ch, '_' | '$') {
                    let len = rest
                        .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '$')))
                        .unwrap_or(rest.len());
                    let word = &rest[..len];
                    if local_only && previous == Some('.') {
                        out.push_str(word);
                    } else {
                        out.push_str(rename(word).as_deref().unwrap_or(word));
                    }
                    rest = &rest[len..];
                    previous = Some(ch);
                } else {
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
