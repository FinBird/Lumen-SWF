use std::collections::{BTreeMap, BTreeSet};

use crate::abc::names::escape_pcode;
use crate::action::pcode::{action_source, format_address, value_to_string};
use crate::action::{Action, ActionList, Op, Value};

/// Renders decoded actions with stable targets and a separate register scope per function.
pub(in crate::diff) fn format_as2_pcode(list: &ActionList, strict: bool) -> Vec<String> {
    let end = list.actions.last().map_or(0, |a| a.address.saturating_add(a.total_len()));
    let targets: Vec<_> = list
        .actions
        .iter()
        .enumerate()
        .map(|(i, a)| {
            a.target().or_else(|| {
                let target = i.checked_add(a.store_size()?)?.checked_add(1)?;
                if target == list.actions.len() {
                    Some(end)
                } else {
                    list.actions.get(target).map(|a| a.address)
                }
            })
        })
        .collect();
    let offsets: BTreeSet<_> = targets.iter().flatten().copied().collect();
    let labels: BTreeMap<_, _> = offsets
        .into_iter()
        .enumerate()
        .map(|(id, address)| {
            let label = if strict {
                format!("loc{}", format_address(address))
            } else if address == end || list.index_of_address(address).is_some() {
                format!("L{id}")
            } else {
                format!("invalid-loc{}", format_address(address))
            };
            (address, label)
        })
        .collect();

    let mut lines = Vec::new();
    let mut scopes = vec![Registers::default()];
    let mut closes: Vec<BlockEnd> = Vec::new();
    for (a, target) in list.actions.iter().zip(targets) {
        while closes.last().is_some_and(|block| block.address <= a.address) {
            close(&mut closes, &mut scopes, &mut lines);
        }
        if let Some(label) = labels.get(&a.address) {
            lines.push(format!("{label}:"));
        }
        if a.ignored && !strict && !matches!(a.op, Op::End | Op::Unknown(_)) {
            continue;
        }
        let regs = scopes.last_mut().expect("the root scope stays open");
        let text = if strict {
            format!("loc{} {}", format_address(a.address), action_source(a))
        } else {
            normalized(a, target.and_then(|t| labels.get(&t).map(String::as_str)), regs)
        };
        lines.push(text);
        if let Some(sizes) = a.container_sizes() {
            let mut sections = Vec::new();
            if let Op::Try(t) = &a.op {
                if t.catch_flag {
                    sections.push(Some("Catch"));
                }
                if t.finally_flag {
                    sections.push(Some("Finally"));
                }
            }
            sections.push(None);
            let function = matches!(a.op, Op::DefineFunction { .. } | Op::DefineFunction2(_));
            if function {
                scopes.push(Registers::for_function(a));
            }
            let mut address = a.address.saturating_add(a.total_len());
            let ends: Vec<_> = sizes
                .into_iter()
                .zip(sections)
                .map(|(size, next)| {
                    address = address.saturating_add(size);
                    BlockEnd { address, next, function }
                })
                .collect();
            closes.extend(ends.into_iter().rev());
        }
    }
    while !closes.is_empty() {
        close(&mut closes, &mut scopes, &mut lines);
    }
    if let Some(label) = labels.get(&end) {
        lines.push(format!("{label}:"));
    }
    lines
}

struct BlockEnd {
    address: u64,
    next: Option<&'static str>,
    function: bool,
}

fn close(closes: &mut Vec<BlockEnd>, scopes: &mut Vec<Registers>, lines: &mut Vec<String>) {
    let block = closes.pop().expect("an open block");
    lines.push("}".into());
    if let Some(next) = block.next {
        lines.push(format!("{next} {{"));
    }
    if block.function {
        scopes.pop();
    }
}

#[derive(Default)]
struct Registers {
    fixed: BTreeMap<u8, String>,
    temps: BTreeMap<u8, usize>,
}

impl Registers {
    fn for_function(a: &Action) -> Self {
        let mut regs = Self::default();
        if let Op::DefineFunction2(f) = &a.op {
            let preloads = [
                (f.preload_this, "this"),
                (f.preload_arguments, "arguments"),
                (f.preload_super, "super"),
                (f.preload_root, "root"),
                (f.preload_parent, "parent"),
                (f.preload_global, "global"),
            ];
            for (_, name) in preloads.into_iter().filter(|(on, _)| *on) {
                regs.fixed.insert(regs.fixed.len() as u8 + 1, name.into());
            }
            for (i, (reg, _)) in f.params.iter().enumerate() {
                if *reg != 0 {
                    regs.fixed.insert(*reg, format!("p{}", i + 1));
                }
            }
        }
        regs
    }

    fn name(&mut self, reg: u8) -> String {
        if let Some(name) = self.fixed.get(&reg) {
            return name.clone();
        }
        let next = self.temps.len();
        format!("r{}", self.temps.entry(reg).or_insert(next))
    }
}

fn normalized(a: &Action, label: Option<&str>, regs: &mut Registers) -> String {
    match &a.op {
        Op::Jump { .. } => format!("Jump {}", label.unwrap_or("invalid-target")),
        Op::If { .. } => format!("If {}", label.unwrap_or("invalid-target")),
        Op::WaitForFrame { frame, skip } => label.map_or_else(
            || format!("WaitForFrame {frame}, skip {skip}"),
            |l| format!("WaitForFrame {frame}, {l}"),
        ),
        Op::WaitForFrame2 { skip } => label.map_or_else(|| format!("WaitForFrame2 skip {skip}"), |l| format!("WaitForFrame2 {l}")),
        Op::StoreRegister(reg) => format!("StoreRegister {}", regs.name(*reg)),
        Op::Push { values, pool } => {
            let pool = pool.as_deref().map(Vec::as_slice);
            let values = values
                .iter()
                .map(|value| match value {
                    Value::Register(reg) => regs.name(*reg),
                    Value::Double(d) if *d == 0.0 && d.is_sign_negative() => "-0.0".into(),
                    Value::Float(f) if *f == 0.0 && f.is_sign_negative() => "-0.0f".into(),
                    _ => value_to_string(value, pool),
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("Push {values}")
        }
        Op::DefineFunction2(f) => {
            let params = f
                .params
                .iter()
                .enumerate()
                .map(|(i, (reg, name))| {
                    let register = if *reg == 0 { "local".into() } else { format!("p{}", i + 1) };
                    format!("{register}:\"{}\"", escape_pcode(name))
                })
                .collect::<Vec<_>>()
                .join(", ");
            let flags = [
                (f.preload_this, "preload this"),
                (f.suppress_this, "suppress this"),
                (f.preload_arguments, "preload arguments"),
                (f.suppress_arguments, "suppress arguments"),
                (f.preload_super, "preload super"),
                (f.suppress_super, "suppress super"),
                (f.preload_root, "preload root"),
                (f.preload_parent, "preload parent"),
                (f.preload_global, "preload global"),
            ];
            let flags = flags
                .into_iter()
                .filter_map(|(on, name)| on.then_some(name))
                .collect::<Vec<_>>()
                .join(", ");
            format!("DefineFunction2 \"{}\"({params}) [{flags}] {{", escape_pcode(&f.name))
        }
        Op::Try(t) if t.catch_flag && t.catch_in_register => format!("Try {} {{", regs.name(t.catch_register)),
        _ => action_source(a),
    }
}
