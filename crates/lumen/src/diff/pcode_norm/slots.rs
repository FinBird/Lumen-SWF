use std::collections::{BTreeSet, HashMap, VecDeque};

use crate::abc::{names::NameCache, Abc, MethodBody, Trait, TraitData};

pub(in crate::diff) fn declared_slot(t: &Trait) -> Option<usize> {
    match t.data {
        TraitData::Slot { slot_id, .. }
        | TraitData::Const { slot_id, .. }
        | TraitData::Class { slot_id, .. }
        | TraitData::Function { slot_id, .. } => Some(slot_id),
        _ => None,
    }
}

/// Reserve the explicit slots first. A conflict makes the layout unusable for resolution.
pub(in crate::diff) fn effective_slots(traits: &[Trait]) -> Option<Vec<Option<usize>>> {
    let mut used = BTreeSet::new();
    for id in traits
        .iter()
        .filter_map(declared_slot)
        .filter(|&id| id != 0)
    {
        if !used.insert(id) {
            return None;
        }
    }
    let mut next = 1;
    Some(
        traits
            .iter()
            .map(|t| {
                declared_slot(t).map(|id| {
                    if id != 0 {
                        return id;
                    }
                    while used.contains(&next) {
                        next += 1;
                    }
                    let assigned = next;
                    next += 1;
                    assigned
                })
            })
            .collect(),
    )
}

pub(super) type MembersById = HashMap<usize, Option<(usize, String)>>;

fn slot_map(abc: &Abc, traits: &[Trait], names: &NameCache, sort_set: bool) -> MembersById {
    let Some(layout) = effective_slots(traits) else {
        return MembersById::default();
    };
    traits
        .iter()
        .zip(layout)
        .filter_map(|(t, id)| Some((id?, Some((t.name, names.multiname(abc, t.name, sort_set))))))
        .collect()
}

fn disp_map(abc: &Abc, traits: &[Trait], names: &NameCache, sort_set: bool) -> MembersById {
    let mut result = MembersById::default();
    for t in traits {
        match t.data {
            TraitData::Method { disp_id, .. }
            | TraitData::Getter { disp_id, .. }
            | TraitData::Setter { disp_id, .. }
                if disp_id != 0 =>
            {
                result
                    .entry(disp_id)
                    .and_modify(|v| *v = None)
                    .or_insert_with(|| Some((t.name, names.multiname(abc, t.name, sort_set))));
            }
            _ => {}
        }
    }
    result
}

fn record_owner<T: Copy + PartialEq>(owners: &mut [Option<Result<T, ()>>], index: usize, owner: T) {
    if let Some(entry) = owners.get_mut(index) {
        match *entry {
            None => *entry = Some(Ok(owner)),
            Some(Ok(old)) if old == owner => {}
            Some(_) => *entry = Some(Err(())),
        }
    }
}

pub(in crate::diff) struct SlotDispResolver {
    global_slots: Vec<MembersById>,
    inst_slots: Vec<MembersById>,
    class_slots: Vec<MembersById>,
    inst_disps: Vec<MembersById>,
    class_disps: Vec<MembersById>,
    method_owner: Vec<Option<Result<(usize, bool), ()>>>,
    method_script: Vec<Option<Result<usize, ()>>>,
}

impl SlotDispResolver {
    pub(in crate::diff) fn new(abc: &Abc, names: &NameCache, sort_set: bool) -> Self {
        let mut global_slots = Vec::with_capacity(abc.scripts.len());
        let mut method_script = vec![None; abc.methods.len()];
        let mut class_script = vec![None; abc.instances.len()];
        let mut method_owner = vec![None; abc.methods.len()];
        for (ordinal, script) in abc.scripts.iter().enumerate() {
            global_slots.push(slot_map(abc, &script.traits, names, sort_set));
            for method in
                std::iter::once(script.init).chain(script.traits.iter().filter_map(Trait::method))
            {
                record_owner(&mut method_script, method, ordinal);
                if let Some(owner) = method_owner.get_mut(method) {
                    *owner = Some(Err(()));
                }
            }
            for t in &script.traits {
                if let TraitData::Class { class, .. } = t.data {
                    record_owner(&mut class_script, class, ordinal);
                }
            }
        }

        let n_cls = abc.instances.len().min(abc.classes.len());
        let mut inst_slots = Vec::with_capacity(n_cls);
        let mut class_slots = Vec::with_capacity(n_cls);
        let mut inst_disps = Vec::with_capacity(n_cls);
        let mut class_disps = Vec::with_capacity(n_cls);
        for (ci, (instance, class)) in abc.instances.iter().zip(&abc.classes).enumerate() {
            for (is_static, init, traits) in [
                (false, instance.iinit, &instance.traits),
                (true, class.cinit, &class.traits),
            ] {
                for method in std::iter::once(init).chain(traits.iter().filter_map(Trait::method)) {
                    record_owner(&mut method_owner, method, (ci, is_static));
                    match class_script[ci] {
                        Some(Ok(script)) => record_owner(&mut method_script, method, script),
                        Some(Err(())) => {
                            if let Some(entry) = method_script.get_mut(method) {
                                *entry = Some(Err(()));
                            }
                        }
                        None => {}
                    }
                }
                let slots = slot_map(abc, traits, names, sort_set);
                let disps = disp_map(abc, traits, names, sort_set);
                if is_static {
                    class_slots.push(slots);
                    class_disps.push(disps);
                } else {
                    inst_slots.push(slots);
                    inst_disps.push(disps);
                }
            }
        }
        Self {
            global_slots,
            inst_slots,
            class_slots,
            inst_disps,
            class_disps,
            method_owner,
            method_script,
        }
    }

    pub(in crate::diff) fn disp_resolvable(
        &self,
        disp_id: usize,
        class_owner: Option<(usize, bool)>,
    ) -> bool {
        disp_id == 0
            || class_owner
                .and_then(|(ci, is_static)| self.disps(ci, is_static)?.get(&disp_id))
                .is_some_and(Option::is_some)
    }

    fn disps(&self, ci: usize, is_static: bool) -> Option<&MembersById> {
        if is_static {
            self.class_disps.get(ci)
        } else {
            self.inst_disps.get(ci)
        }
    }

    pub(super) fn resolve_slot<'a>(
        &'a self,
        source: SlotSource,
        slot_id: usize,
        method: usize,
        act_slots: &'a MembersById,
    ) -> Option<&'a (usize, String)> {
        let slots = match source {
            SlotSource::Activation => act_slots,
            SlotSource::Global => {
                let script = self.method_script.get(method).copied().flatten()?.ok()?;
                self.global_slots.get(script)?
            }
            SlotSource::This => {
                let (ci, is_static) = self.method_owner.get(method).copied().flatten()?.ok()?;
                if is_static {
                    self.class_slots.get(ci)?
                } else {
                    self.inst_slots.get(ci)?
                }
            }
            SlotSource::Other => return None,
        };
        slots.get(&slot_id)?.as_ref()
    }

    pub(super) fn resolve_disp(
        &self,
        source: SlotSource,
        disp_id: usize,
        method: usize,
    ) -> Option<&(usize, String)> {
        if source != SlotSource::This {
            return None;
        }
        let (ci, is_static) = self.method_owner.get(method).copied().flatten()?.ok()?;
        self.disps(ci, is_static)?.get(&disp_id)?.as_ref()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SlotSource {
    This,
    Global,
    Activation,
    Other,
}

pub(super) fn activation_slot_map(
    abc: &Abc,
    body: &MethodBody,
    names: &NameCache,
    sort_set: bool,
) -> MembersById {
    slot_map(abc, &body.traits, names, sort_set)
}

#[derive(Default)]
pub(super) struct SlotTracker {
    stack: VecDeque<SlotSource>,
    scopes: Vec<SlotSource>,
    scope_known: bool,
    registers: HashMap<i64, SlotSource>,
}

impl SlotTracker {
    pub(super) fn reset(&mut self) {
        self.stack.clear();
        self.scopes.clear();
        self.scope_known = false;
        self.registers.clear();
    }

    pub(super) fn start(&mut self) {
        self.reset();
        self.scope_known = true;
        self.registers.insert(0, SlotSource::This);
    }

    fn store(&mut self, register: i64, source: SlotSource) {
        if source == SlotSource::Other {
            self.registers.remove(&register);
        } else {
            self.registers.insert(register, source);
        }
    }

    fn push(&mut self, source: SlotSource) -> SlotSource {
        if self.stack.len() >= 128 {
            self.stack.pop_front();
        }
        self.stack.push_back(source);
        source
    }

    fn pop(&mut self) -> SlotSource {
        self.stack.pop_back().unwrap_or(SlotSource::Other)
    }

    /// Returns the proven receiver before a slot/dispatch instruction changes the stack.
    pub(super) fn step(&mut self, code: u8, ops: &[i64]) -> SlotSource {
        let operand = ops.first().copied().unwrap_or(-1);
        match code {
            0x2a => return self.push(self.stack.back().copied().unwrap_or(SlotSource::Other)),
            0x2b => {
                let len = self.stack.len();
                if len >= 2 {
                    self.stack.swap(len - 1, len - 2);
                }
            }
            0x29 => {
                self.pop();
            }
            0x64 => return self.push(SlotSource::Global),
            0x57 => return self.push(SlotSource::Activation),
            0x1c | 0x30 => {
                let scope = self.pop();
                if self.scope_known {
                    self.scopes.push(scope);
                }
            }
            0x1d => {
                if self.scopes.pop().is_none() {
                    self.scope_known = false;
                }
            }
            0x65 => {
                let source = usize::try_from(operand)
                    .ok()
                    .and_then(|i| self.scopes.get(i))
                    .copied()
                    .unwrap_or(SlotSource::Other);
                return self.push(source);
            }
            0x62 | 0xd0..=0xd3 => {
                let register = if code == 0x62 {
                    operand
                } else {
                    i64::from(code - 0xd0)
                };
                return self.push(
                    self.registers
                        .get(&register)
                        .copied()
                        .unwrap_or(SlotSource::Other),
                );
            }
            0x63 | 0xd4..=0xd7 => {
                let register = if code == 0x63 {
                    operand
                } else {
                    i64::from(code - 0xd4)
                };
                let source = self.pop();
                self.store(register, source);
            }
            0x08 => self.store(operand, SlotSource::Other),
            0x6c => {
                let source = self.pop();
                self.push(SlotSource::Other);
                return source;
            }
            0x6d => {
                self.pop();
                return self.pop();
            }
            0x43 => {
                let argc = ops
                    .get(1)
                    .copied()
                    .and_then(|value| usize::try_from(value).ok())
                    .unwrap_or(0);
                self.stack.truncate(self.stack.len().saturating_sub(argc));
                let receiver = self.pop();
                self.push(SlotSource::Other);
                return receiver;
            }
            0x20..=0x28 | 0x2c..=0x2f | 0x31 | 0x33 | 0x34 | 0x40 | 0x54 => {
                self.push(SlotSource::Other);
            }
            _ => self.reset(),
        }
        SlotSource::Other
    }
}

#[cfg(test)]
mod tests {
    use super::{SlotSource, SlotTracker};

    #[test]
    fn tracker_discards_only_available_arguments() {
        let mut tracker = SlotTracker::default();
        tracker.start();
        tracker.step(0xd0, &[]);
        assert!(tracker.step(0x43, &[1, i64::from(u32::MAX >> 2)]) == SlotSource::Other);
        assert_eq!(tracker.stack.len(), 1);
    }

    #[test]
    fn tracker_forgets_scope_and_locals_at_merges() {
        let mut tracker = SlotTracker::default();
        tracker.start();
        tracker.step(0x64, &[]);
        tracker.step(0x30, &[]);
        tracker.step(0xd0, &[]);
        tracker.step(0x30, &[]);
        assert!(tracker.step(0x65, &[1]) == SlotSource::This);
        tracker.step(0x57, &[]);
        tracker.step(0xd5, &[]);
        tracker.reset();
        assert!(tracker.step(0xd1, &[]) == SlotSource::Other);
        assert!(tracker.step(0x65, &[1]) == SlotSource::Other);
    }
}
