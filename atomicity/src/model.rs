//! Section state, steps, mover classes, enabledness, effect, observation and footprint of one step.
use vstd::prelude::*;
use crate::*;

verus! {
/// Non-ghost image of one lock cell: payload with read-only data, lock holder, kill mark or dynamic owner.
pub ghost struct SectionCell<V> { pub value: V, pub lock: RwLockState, pub control: LockControl }

/// Lock cells by object id, and the hardware cr3/pcid word of each cpu.
pub ghost struct SectionState<O, V> { pub objs: Map<O, SectionCell<V>>, pub words: Map<CpuId, usize> }

impl<O, V> SectionState<O, V> {
    /// The state with the cell of `obj` replaced or added.
    pub open spec fn with_cell(self, obj: O, cell: SectionCell<V>) -> SectionState<O, V> { SectionState { objs: self.objs.insert(obj, cell), ..self } }
}

/// Object ids that a write hold of another object covers: a 2M window is covered by its table's big lock in Write mode.
pub trait CoveredBy: Sized { spec fn parent(self) -> Option<Self>; }

pub ghost enum Refusal { Killed, DepthConflict { requested: LockOwnerId, observed_owner: LockOwnerId } }

#[allow(inconsistent_fields)]
pub ghost enum SectionStep<O, V> {
    /// wlock, rlock, window lock, successful *_unless_killed, dynamic_wlock Acquired (control = DynamicProcess(requested)).
    Acquire { obj: O, mode: TypedLockMode, token: LockToken, control: LockControl },
    /// *_unless_killed returning None, dynamic_wlock returning Killed: an observation of the kill mark, no change.
    /// dynamic_wlock returning DepthConflict: no change, and no observation of the cell (TCB item (d)).
    AcquireRefused { obj: O, refusal: Refusal },
    /// try_wlock_and_mark_kill, try_wlock_dynamic_and_mark_kill (success).
    AcquireAndMark { obj: O, token: LockToken, killer: KillerInfo },
    /// wunlock, runlock, window unlock; `dynamic` clears the recorded owner (dynamic_wunlock).
    Release { obj: O, dynamic: bool },
    Downgrade { obj: O, token: LockToken },
    /// borrow, borrow_typed, take, borrow_rodata, L2 entry get, L1 reads.
    Read { obj: O },
    /// borrow_mut over its whole lifetime, put, l2_entry_set_published_{locked,unlocked}.
    Write { obj: O, value: V },
    MarkKill { obj: O, killer: KillerInfo },
    Unkill { obj: O },
    /// insert_with_perm: the entry is born write-held by the inserter.
    Insert { obj: O, cell: SectionCell<V> },
    Remove { obj: O },
    /// TrustedAtomicUsize::load and store; `entry` is the needflush entry whose write hold covers the access.
    WordLoad { word: CpuId, entry: Option<O> },
    WordStore { word: CpuId, value: usize, entry: Option<O> },
    /// update_ghost, set_ghost, set_total_free_pages_ghost, update_lock_id, enter_kernel_view_release, the L1 token moves.
    Ghost,
    /// kernel_step_boundary_raw: the section delimiter.
    Boundary,
    /// The environment events of kernel_env_step_spec.rs; Phase 4 gives them footprints.
    Env,
}

pub ghost enum Mover { Right, Left, Both, NonMover }

pub open spec fn mover<O, V>(s: SectionStep<O, V>) -> Mover {
    match s {
        SectionStep::Acquire { .. } => Mover::Right,
        // Marks are monotone except on cpus (Q2).
        SectionStep::AcquireRefused { refusal: Refusal::Killed, .. } => Mover::Right,
        // Q1: the refusal observes only that the object exists.
        SectionStep::AcquireRefused { refusal: Refusal::DepthConflict { .. }, .. } => Mover::Both,
        // A right mover (the acquire) composed with a left mover (the mark).
        SectionStep::AcquireAndMark { .. } => Mover::NonMover,
        SectionStep::Release { .. } | SectionStep::Downgrade { .. } | SectionStep::MarkKill { .. } => Mover::Left,
        // Q2.
        SectionStep::Unkill { .. } => Mover::Right,
        SectionStep::Read { .. } | SectionStep::Write { .. } | SectionStep::Insert { .. } | SectionStep::Remove { .. } => Mover::Both,
        // Q3: a word access covered by its needflush entry is a both mover.
        SectionStep::WordLoad { entry, .. } => if entry is Some { Mover::Both } else { Mover::NonMover },
        SectionStep::WordStore { entry, .. } => if entry is Some { Mover::Both } else { Mover::NonMover },
        SectionStep::Ghost | SectionStep::Boundary | SectionStep::Env => Mover::Both,
    }
}

pub open spec fn write_held_by<O, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool {
    st.objs.dom().contains(obj) && st.objs[obj].lock is Write && st.objs[obj].lock->Write_thread_id == cpu
}

pub open spec fn read_held_by<O, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool {
    st.objs.dom().contains(obj) && st.objs[obj].lock is Read && st.objs[obj].lock->Read_reader_map.dom().contains(cpu)
}

pub open spec fn held_by<O, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool { write_held_by(st, obj, cpu) || read_held_by(st, obj, cpu) }

/// P2 as a predicate: a read needs a hold of the object or a write hold of its parent; a write needs a write hold of either.
pub open spec fn read_covered<O: CoveredBy, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool {
    held_by(st, obj, cpu) || (obj.parent() is Some && write_held_by(st, obj.parent()->Some_0, cpu))
}

pub open spec fn write_covered<O: CoveredBy, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool {
    write_held_by(st, obj, cpu) || (obj.parent() is Some && write_held_by(st, obj.parent()->Some_0, cpu))
}

/// The lock hierarchy: `cpu` holds no object whose parent is `obj` (`wunlock_pagetable` and `runlock_pagetable` require it).
pub open spec fn no_child_held_by<O: CoveredBy, V>(st: SectionState<O, V>, obj: O, cpu: CpuId) -> bool {
    forall|o: O| #![trigger held_by(st, o, cpu)] o.parent() == Some(obj) ==> !held_by(st, o, cpu)
}

/// Every held object with a parent has its parent held by the same cpu (`lock_window` borrows the table under its big lock).
pub open spec fn hierarchy_wf<O: CoveredBy, V>(st: SectionState<O, V>) -> bool {
    forall|o: O, cpu: CpuId| #![trigger held_by(st, o, cpu)] held_by(st, o, cpu) && o.parent() is Some ==> held_by(st, o.parent()->Some_0, cpu)
}

/// The reader map of a read-held lock, empty otherwise (`rlock_ensures`).
pub open spec fn readers_or_empty(lock: RwLockState) -> Map<LockThreadId, LockToken> { if lock is Read { lock->Read_reader_map } else { Map::empty() } }

/// The lock after `cpu` releases its hold (`wunlock_ensures`, `runlock_ensures`): free once no reader remains.
pub open spec fn without_holder(lock: RwLockState, cpu: CpuId) -> RwLockState {
    match lock {
        RwLockState::Read { reader_map } => if reader_map.remove(cpu).dom().is_empty() { RwLockState::None } else { RwLockState::Read { reader_map: reader_map.remove(cpu) } },
        _ => RwLockState::None,
    }
}

pub open spec fn step_enabled<O: CoveredBy, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>) -> bool {
    match s {
        SectionStep::Acquire { obj, mode: TypedLockMode::Write, control, .. } =>
            st.objs.dom().contains(obj) && st.objs[obj].lock is None && !(st.objs[obj].control is Killed) && !(control is Killed)
            && (obj.parent() is Some ==> held_by(st, obj.parent()->Some_0, cpu)),
        SectionStep::Acquire { obj, mode: TypedLockMode::Read, control, .. } =>
            st.objs.dom().contains(obj) && !(st.objs[obj].lock is Write) && !(st.objs[obj].control is Killed) && !(control is Killed)
            && (obj.parent() is Some ==> held_by(st, obj.parent()->Some_0, cpu)),
        SectionStep::AcquireRefused { obj, refusal: Refusal::Killed } => st.objs.dom().contains(obj) && st.objs[obj].control is Killed,
        SectionStep::AcquireRefused { obj, refusal: Refusal::DepthConflict { requested, observed_owner } } =>
            st.objs.dom().contains(obj) && observed_owner < requested && !(observed_owner is High),
        SectionStep::AcquireAndMark { obj, .. } =>
            st.objs.dom().contains(obj) && st.objs[obj].lock is None && !(st.objs[obj].control is Killed) && (obj.parent() is Some ==> held_by(st, obj.parent()->Some_0, cpu)),
        SectionStep::Release { obj, dynamic } => held_by(st, obj, cpu) && no_child_held_by(st, obj, cpu) && (dynamic ==> !(st.objs[obj].control is Killed)),
        SectionStep::Downgrade { obj, .. } => write_held_by(st, obj, cpu),
        SectionStep::Read { obj } => st.objs.dom().contains(obj) && read_covered(st, obj, cpu),
        SectionStep::Write { obj, .. } => st.objs.dom().contains(obj) && write_covered(st, obj, cpu),
        SectionStep::MarkKill { obj, .. } => write_held_by(st, obj, cpu) && !(st.objs[obj].control is Killed),
        SectionStep::Unkill { obj } => write_held_by(st, obj, cpu) && st.objs[obj].control is Killed,
        SectionStep::Insert { obj, cell } =>
            !st.objs.dom().contains(obj) && cell.lock is Write && cell.lock->Write_thread_id == cpu && (obj.parent() is Some ==> held_by(st, obj.parent()->Some_0, cpu)),
        SectionStep::Remove { obj } => (write_held_by(st, obj, cpu) || (st.objs.dom().contains(obj) && st.objs[obj].lock is None)) && no_child_held_by(st, obj, cpu),
        SectionStep::WordLoad { word, entry } => st.words.dom().contains(word) && (entry is Some ==> write_held_by(st, entry->Some_0, cpu)),
        SectionStep::WordStore { word, entry, .. } => st.words.dom().contains(word) && (entry is Some ==> write_held_by(st, entry->Some_0, cpu)),
        SectionStep::Ghost | SectionStep::Boundary | SectionStep::Env => true,
    }
}

pub open spec fn step_apply<O, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>) -> SectionState<O, V> {
    match s {
        SectionStep::Acquire { obj, mode: TypedLockMode::Write, token, control } =>
            st.with_cell(obj, SectionCell { lock: RwLockState::Write { thread_id: cpu, lock_id: token }, control, ..st.objs[obj] }),
        SectionStep::Acquire { obj, mode: TypedLockMode::Read, token, .. } =>
            st.with_cell(obj, SectionCell { lock: RwLockState::Read { reader_map: readers_or_empty(st.objs[obj].lock).insert(cpu, token) }, ..st.objs[obj] }),
        SectionStep::AcquireRefused { .. } | SectionStep::Read { .. } | SectionStep::WordLoad { .. } | SectionStep::Ghost | SectionStep::Boundary | SectionStep::Env => st,
        SectionStep::AcquireAndMark { obj, token, killer } =>
            st.with_cell(obj, SectionCell { lock: RwLockState::Write { thread_id: cpu, lock_id: token }, control: LockControl::Killed(killer), ..st.objs[obj] }),
        SectionStep::Release { obj, dynamic } =>
            st.with_cell(obj, SectionCell { lock: without_holder(st.objs[obj].lock, cpu), control: if dynamic { LockControl::Clear } else { st.objs[obj].control }, ..st.objs[obj] }),
        SectionStep::Downgrade { obj, token } => st.with_cell(obj, SectionCell { lock: RwLockState::Read { reader_map: Map::empty().insert(cpu, token) }, ..st.objs[obj] }),
        SectionStep::Write { obj, value } => st.with_cell(obj, SectionCell { value, ..st.objs[obj] }),
        SectionStep::MarkKill { obj, killer } => st.with_cell(obj, SectionCell { control: LockControl::Killed(killer), ..st.objs[obj] }),
        SectionStep::Unkill { obj } => st.with_cell(obj, SectionCell { control: LockControl::Clear, ..st.objs[obj] }),
        SectionStep::Insert { obj, cell } => st.with_cell(obj, cell),
        SectionStep::Remove { obj } => SectionState { objs: st.objs.remove(obj), ..st },
        SectionStep::WordStore { word, value, .. } => SectionState { words: st.words.insert(word, value), ..st },
    }
}

/// What a step returns to exec code from shared state.
pub ghost enum Observation<V> { Unit, Value(V), Word(usize) }

/// An `AcquireRefused` carries its observation in the label: enabledness checks a `Killed` mark against the state, and
/// a `DepthConflict` pair of owners only against each other.
pub open spec fn step_observes<O, V>(st: SectionState<O, V>, cpu: CpuId, s: SectionStep<O, V>) -> Observation<V> {
    match s {
        SectionStep::Read { obj } => Observation::Value(st.objs[obj].value),
        SectionStep::WordLoad { word, .. } => Observation::Word(st.words[word]),
        _ => Observation::Unit,
    }
}

/// The objects the step reads or changes; empty for the word steps, `Ghost`, `Boundary` and `Env`.
pub open spec fn footprint<O, V>(s: SectionStep<O, V>) -> Set<O> {
    match s {
        SectionStep::Acquire { obj, .. } | SectionStep::AcquireRefused { obj, .. } | SectionStep::AcquireAndMark { obj, .. } | SectionStep::Release { obj, .. }
        | SectionStep::Downgrade { obj, .. } | SectionStep::Read { obj } | SectionStep::Write { obj, .. } | SectionStep::MarkKill { obj, .. }
        | SectionStep::Unkill { obj } | SectionStep::Insert { obj, .. } | SectionStep::Remove { obj } => set![obj],
        _ => Set::empty(),
    }
}

/// The cr3/pcid words the step reads or changes.
pub open spec fn word_footprint<O, V>(s: SectionStep<O, V>) -> Set<CpuId> {
    match s {
        SectionStep::WordLoad { word, .. } | SectionStep::WordStore { word, .. } => set![word],
        _ => Set::empty(),
    }
}
}
