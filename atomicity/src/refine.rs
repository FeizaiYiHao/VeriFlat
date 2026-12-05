//! Refinement: the projection of the kernel's lock cells to `SectionCell` and one lemma per primitive contract that shows the contract is a model step.
//!
//! Each lemma `<contract>_implies_<step>` takes the primitive's `*_ensures` spec, or its inline clauses copied with
//! `old(self).spec_index(key)` / `final(self).spec_index(key)` (or `entry_lock(i)`) renamed to the cells `old` / `new`,
//! plus the `requires` clauses of the primitive that state the caller's hold. It concludes that the step is enabled in
//! the section state `st` whose cell `obj` is the image of `old`, and that applying it gives `st` with the image of
//! `new` at `obj`. Further premises are model-level facts that the contract does not state; each lemma's doc comment
//! names the kernel fact that supplies them. `v_old` and `v_new` are the caller's projections of the payload and
//! read-only data (`KernelObjValue`); lock operations take `v_new == v_old`, which the caller derives from the
//! contract's `view()` and `view_rodata()` equalities.
//!
//! # Primitives with no lemma
//!
//! - O1, `pagetable_concurrent_util.rs`: `get_entry_l2`, `get_entry_2m_l2`, `get_entry_l1`, `get_nonempty_entry_l1`,
//!   `get_l2_entry_word` and `get_l2_entry_word_write_held` read window state (the L2 entry and its L1 page) under the
//!   table's read hold only; their `requires` names no hold of the window by the caller (`get_l2_entry_word` requires
//!   the window free, `get_l2_entry_word_write_held` write-held by some thread), so `read_covered` for their `Read`
//!   cannot be derived. `L2EntryLock::get` and `borrow_l1`, which they call, have no `requires` at all.
//! - `LockCell::borrow_rodata`, `LockedMap::borrow_rodata`: no hold in `requires`; `view_rodata()` is part of the
//!   cell's value, so their `Read` is not enabled. The rule that makes them sound (read-only data of a live object never
//!   changes) is not a model step yet.
//! - `UnLockedMap::borrow` (`owning_container` of an allocator, scheduler or offline-flag table): the entry's plain
//!   fields are not in any cell of the model.
//! - `UnLockedMap::insert_with_perm`: it publishes an entry whose nested locks are all free
//!   (`nested_locks_free_or_write_held_by(None)`), while the model's `Insert` requires the new cell write-held by the
//!   inserter. Model and contract disagree; an `Insert` of a free cell needs a model change.
//! - `l2_entry_take_l1`, `l2_entry_put_l1` and their `_unlocked` variants: they change `l1()`, which is part of a
//!   window's value `(PageEntry, Option<PageMap>)`, so they are `Write` steps on the window and not `Ghost` steps as the
//!   proposal lists them. The locked variants require the window write-held by the token's thread; the `_unlocked`
//!   variants require it free and rely on the table's write hold, which their `requires` does not state.
//!
//! - `TrustedAtomicUsize::load` and `store`: the type is private to the kernel crate (`mod cpu_hw_cr3_pcid_cells_t` is not
//!   public), so the two word lemmas refine the exported wrapper `AtomicPcidCr3::load` and `store`. The store in
//!   `AtomicPcidCr3::ipi_remote_running_to_idle_raw` (another cpu's word, `entry == None`) has its own contract and no
//!   lemma.
//! - The state projection: `kernel_k_cell` gives the cell of one object, but `kernel_k_to_section_state` is not defined.
//!   vstd's `Map` is finite here, so its domain must be built as a finite `Set` (the union of each family's image,
//!   including every table's windows) with a finiteness proof, not as a comprehension.
//!
//! Contract gaps inside lemmas that exist:
//! - `LockedArray::unkill` states neither `control()` nor `view()` of the cell after the call (`!being_killed()` allows
//!   `Clear` and `DynamicProcess`); `unkill_ensures_implies_unkill_step` takes `new.control() == LockControl::Clear` and
//!   `v_new == v_old` as premises that no contract supplies. The free `unkill` (`locked_points_to.rs`) states `view()`.
//! - `LockedMap::mark_kill` does not state that the mark records its `killer_info` argument (`LockedArray::mark_kill`
//!   and the free `mark_kill` do); the lemma's step takes the killer from the post-state.
use vstd::prelude::*;
use crate::*;

verus! {
impl CoveredBy for KernelObjId {
    open spec fn parent(self) -> Option<KernelObjId> { match self { KernelObjId::PageTableWindow(pt, _) => Some(KernelObjId::PageTable(pt)), _ => None } }
}

/// Payload `view()` and read-only data `view_rodata()` of one object, by family (`()` read-only data is left out).
/// A 2M window holds its L2 entry and the L1 page that entry owns. The allocator families have one variant per size.
pub ghost enum KernelObjValue {
    Container(Container, ReadOnlyNode<ContainerRO>),
    Process(Process, ReadOnlyNode<ProcessRO>),
    Thread(Thread),
    Endpoint(Endpoint),
    SchedulerShard(SchedulerShard),
    PcidAllocator(PcidAllocator),
    CpuSet(CpuSet),
    PageTable(PageTableBigLocked),
    PageTableWindow(PageEntry, Option<PageMap>),
    IommuTable(IommuTable),
    IommuRootTable(IommuRootTable),
    Page(Page),
    Cpu(Cpu),
    PcidNeedFlush(PcidNeedFlush),
    CpuOfflineFlag(OfflineFlag),
    AllocatorQuota4k(AllocatorQuota<ALLOCATOR_SIZE_4K>),
    AllocatorQuota2m(AllocatorQuota<ALLOCATOR_SIZE_2M>),
    AllocatorQuota1g(AllocatorQuota<ALLOCATOR_SIZE_1G>),
    AllocatorCache4k(AllocatorCache<ALLOCATOR_SIZE_4K>),
    AllocatorCache2m(AllocatorCache<ALLOCATOR_SIZE_2M>),
    AllocatorCache1g(AllocatorCache<ALLOCATOR_SIZE_1G>),
    AllocatorGlobalPool4k(GlobalPool<ALLOCATOR_SIZE_4K>),
    AllocatorGlobalPool2m(GlobalPool<ALLOCATOR_SIZE_2M>),
    AllocatorGlobalPool1g(GlobalPool<ALLOCATOR_SIZE_1G>),
}

/// The section cell of a lock cell with value `value`.
pub open spec fn lock_image<T, ROT, GhostT, const K: bool, I>(cell: LockCell<T, ROT, GhostT, K, I>, value: KernelObjValue) -> SectionCell<KernelObjValue> {
    SectionCell { value, lock: cell.locking_thread(), control: cell.control() }
}

/// The section cell of a 2M window's L2 entry with value `value`; a window lock has no kill mark or dynamic owner.
pub open spec fn window_image(entry: L2EntryLock, value: KernelObjValue) -> SectionCell<KernelObjValue> {
    SectionCell { value, lock: entry.locking_thread(), control: LockControl::Clear }
}

/// The value of a 2M window: its L2 entry and the L1 page the entry owns.
pub open spec fn window_value(entry: L2EntryLock) -> KernelObjValue {
    KernelObjValue::PageTableWindow(entry.view(), if entry.l1() is Some { Some(entry.l1()->Some_0.value()) } else { None })
}

/// The section cell of `obj` in `k`, if `obj` exists.
pub open spec fn kernel_k_cell(k: KernelK, obj: KernelObjId) -> Option<SectionCell<KernelObjValue>> {
    match obj {
        KernelObjId::Container(p) => {
            let c = k.ctn_mp.spec_index(p);
            if k.ctn_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::Container(c.view(), c.view_rodata()))) } else { None }
        },
        KernelObjId::Process(p) => {
            let c = k.prc_mp.spec_index(p);
            if k.prc_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::Process(c.view(), c.view_rodata()))) } else { None }
        },
        KernelObjId::Thread(p) => {
            let c = k.thrd_mp.spec_index(p);
            if k.thrd_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::Thread(c.view()))) } else { None }
        },
        KernelObjId::Endpoint(p) => {
            let c = k.ep_mp.spec_index(p);
            if k.ep_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::Endpoint(c.view()))) } else { None }
        },
        KernelObjId::SchedulerShard(p, cpu) => {
            let c = k.sched_mp.spec_index(p).shards.spec_index(cpu).view();
            if k.sched_mp.dom().contains(p) && cpu < NUM_CPUS { Some(lock_image(c, KernelObjValue::SchedulerShard(c.view()))) } else { None }
        },
        KernelObjId::PcidAllocator(p) => {
            let c = k.pcid_allc_mp.spec_index(p);
            if k.pcid_allc_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::PcidAllocator(c.view()))) } else { None }
        },
        KernelObjId::CpuSet(p) => {
            let c = k.cpu_set_mp.spec_index(p);
            if k.cpu_set_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::CpuSet(c.view()))) } else { None }
        },
        KernelObjId::PageTable(p) => {
            let c = k.pt_mp.spec_index(p);
            if k.pt_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::PageTable(c.view()))) } else { None }
        },
        KernelObjId::PageTableWindow(p, w) => {
            let whole = WholePageTable { higher: k.pt_mp.spec_index(p).view().higher, lower: k.pt_lower.view()[p] };
            let l2_page = whole.window_l2_page(w.l4i(), w.l3i());
            let entry = whole.lower.l2_page(l2_page).entry_lock(w.l2i());
            if k.pt_mp.dom().contains(p) && k.pt_lower.view().dom().contains(p) && w.wf() && whole.window_exists(w.l4i(), w.l3i())
                && whole.lower.l2_perms.dom().contains(l2_page) { Some(window_image(entry, window_value(entry))) } else { None }
        },
        KernelObjId::IommuTable(p) => {
            let c = k.it_mp.spec_index(p);
            if k.it_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::IommuTable(c.view()))) } else { None }
        },
        KernelObjId::IommuRootTable(b) => if b == k.irt.view().table_base() { Some(lock_image(k.irt.lock(), KernelObjValue::IommuRootTable(k.irt.view()))) } else { None },
        KernelObjId::Page(i) => if i < NUM_PAGES { Some(lock_image(k.pg_arr.spec_index(i).view(), KernelObjValue::Page(k.pg_arr.spec_index(i).view().view()))) } else { None },
        KernelObjId::Cpu(i) => if i < NUM_CPUS { Some(lock_image(k.cpu_arr.spec_index(i).view(), KernelObjValue::Cpu(k.cpu_arr.spec_index(i).view().view()))) } else { None },
        KernelObjId::PcidNeedFlush(cpu, pcid) => {
            let c = k.pcid_needflush.spec_index(cpu, pcid);
            if cpu < NUM_CPUS && pcid < PCID_MAX { Some(lock_image(c, KernelObjValue::PcidNeedFlush(c.view()))) } else { None }
        },
        KernelObjId::CpuOfflineFlag(p, cpu) => {
            let c = k.cpu_offline_mp.spec_index(p).flags.spec_index(cpu).view();
            if k.cpu_offline_mp.dom().contains(p) && cpu < NUM_CPUS { Some(lock_image(c, KernelObjValue::CpuOfflineFlag(c.view()))) } else { None }
        },
        KernelObjId::AllocatorQuota(size, p) => match size {
            PageSize::SZ4k => {
                let c = k.allc_4k_mp.spec_index(p).quota;
                if k.allc_4k_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::AllocatorQuota4k(c.view()))) } else { None }
            },
            PageSize::SZ2m => {
                let c = k.allc_2m_mp.spec_index(p).quota;
                if k.allc_2m_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::AllocatorQuota2m(c.view()))) } else { None }
            },
            PageSize::SZ1g => {
                let c = k.allc_1g_mp.spec_index(p).quota;
                if k.allc_1g_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::AllocatorQuota1g(c.view()))) } else { None }
            },
        },
        KernelObjId::AllocatorCache(size, p, cpu) => match size {
            PageSize::SZ4k => {
                let c = k.allc_4k_mp.spec_index(p).cpu_caches.spec_index(cpu).view();
                if k.allc_4k_mp.dom().contains(p) && cpu < NUM_CPUS { Some(lock_image(c, KernelObjValue::AllocatorCache4k(c.view()))) } else { None }
            },
            PageSize::SZ2m => {
                let c = k.allc_2m_mp.spec_index(p).cpu_caches.spec_index(cpu).view();
                if k.allc_2m_mp.dom().contains(p) && cpu < NUM_CPUS { Some(lock_image(c, KernelObjValue::AllocatorCache2m(c.view()))) } else { None }
            },
            PageSize::SZ1g => {
                let c = k.allc_1g_mp.spec_index(p).cpu_caches.spec_index(cpu).view();
                if k.allc_1g_mp.dom().contains(p) && cpu < NUM_CPUS { Some(lock_image(c, KernelObjValue::AllocatorCache1g(c.view()))) } else { None }
            },
        },
        KernelObjId::AllocatorGlobalPool(size, p) => match size {
            PageSize::SZ4k => {
                let c = k.allc_4k_mp.spec_index(p).global_pool;
                if k.allc_4k_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::AllocatorGlobalPool4k(c.view()))) } else { None }
            },
            PageSize::SZ2m => {
                let c = k.allc_2m_mp.spec_index(p).global_pool;
                if k.allc_2m_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::AllocatorGlobalPool2m(c.view()))) } else { None }
            },
            PageSize::SZ1g => {
                let c = k.allc_1g_mp.spec_index(p).global_pool;
                if k.allc_1g_mp.dom().contains(p) { Some(lock_image(c, KernelObjValue::AllocatorGlobalPool1g(c.view()))) } else { None }
            },
        },
    }
}

/// The cr3/pcid word of cpu `c` in `k`. `AtomicPcidCr3` exposes only the decoded `(cr3, pcid)` pair of its private
/// `TrustedAtomicUsize`, so the word is projected as their bitwise or, which equals the raw word under
/// `AtomicPcidCr3::inv`.
pub open spec fn kernel_k_word(k: KernelK, c: CpuId) -> usize { k.cpu_hw_cr3_pcid[c as int].view().0 | k.cpu_hw_cr3_pcid[c as int].view().1 }

// ---------------------------------------------------------------- acquire

/// `wlock`, `wlock_unless_killed` `Some`, `wlock_object_minor`, array and token `wlock` (`wlock_ensures`) is
/// `Acquire { Write }` keeping `control`. Extra premises: `!(old.control() is Killed)` from the `Some` arm's
/// `!being_killed()` on a family with kill state, and on one without from the absence of any marking primitive for it;
/// `!(obj is PageTableWindow)`, every family but windows (`impl CoveredBy` gives `parent() is None`).
pub proof fn wlock_ensures_implies_acquire_write_step<T: LockInvTrait + LockMajorTrait, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>,
    new: LockCell<T, ROT, GhostT, K, I>, lock_id: LockId, lctx: LocalContext, lock_perm: LockPerm, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId,
    cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        wlock_ensures(old, new, lock_id, &lctx, lock_perm),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
        !(old.control() is Killed),
        !(obj is PageTableWindow),
    ensures
        step_enabled(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Write, token: lock_perm.lock_id(), control: old.control() }),
        step_apply(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Write, token: lock_perm.lock_id(), control: old.control() })
            == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `rlock`, `has_kill_state_rlock`, `rlock_unless_killed` `Some` (`rlock_ensures`) is `Acquire { Read }`. Extra
/// premises as for `wlock_ensures_implies_acquire_write_step`.
pub proof fn rlock_ensures_implies_acquire_read_step<T: LockInvTrait + LockMajorTrait, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>,
    new: LockCell<T, ROT, GhostT, K, I>, lock_id: LockId, lctx: LocalContext, lock_perm: LockPerm, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId,
    cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        rlock_ensures(old, new, lock_id, &lctx, lock_perm),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
        !(old.control() is Killed),
        !(obj is PageTableWindow),
    ensures
        step_enabled(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Read, token: lock_perm.lock_id(), control: old.control() }),
        step_apply(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Read, token: lock_perm.lock_id(), control: old.control() })
            == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `l2_entry_lock` (`window_wlock_ensures`) is `Acquire { Write }` of a window. Extra premise:
/// `obj.parent() is Some ==> held_by(st, obj.parent()->Some_0, cpu)` from `lock_window`, which reaches the L2 page
/// through the table borrowed under the table's big lock.
pub proof fn window_wlock_ensures_implies_acquire_write_step(old: L2EntryLock, new: L2EntryLock, lock_id: LockId, lctx: LocalContext, lock_perm: LockPerm,
    st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        window_wlock_ensures(old, new, lock_id, &lctx, lock_perm),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == window_image(old, v_old),
        v_new == v_old,
        obj.parent() is Some ==> held_by(st, obj.parent()->Some_0, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Write, token: lock_perm.lock_id(), control: LockControl::Clear }),
        step_apply(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Write, token: lock_perm.lock_id(), control: LockControl::Clear })
            == st.with_cell(obj, window_image(new, v_new)),
{
}

/// `dynamic_wlock` (`dynamic_wlock_ensures`): `Acquired` is `Acquire { Write, DynamicProcess(requested) }`, `Killed` is
/// `AcquireRefused { Killed }`, `DepthConflict` is `AcquireRefused { DepthConflict }`. Extra premise:
/// `!(obj is PageTableWindow)` (dynamic locks are processes). `cpu == old_lctx.thread_id()` reaches the `Acquired`
/// arm's `new_lctx.thread_id()` through `lock_ensures`.
pub proof fn dynamic_wlock_ensures_implies_acquire_or_refused_step<T: LockInvTrait + LockMajorTrait, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>,
    new: LockCell<T, ROT, GhostT, K, I>, old_lctx: LocalContext, new_lctx: LocalContext, lock_id: LockId, obj_id: KernelObjId, requested: LockOwnerId,
    ret: DynamicWLockResult, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        dynamic_wlock_ensures(old, new, &old_lctx, &new_lctx, lock_id, obj_id, requested, ret),
        cpu == old_lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
        !(obj is PageTableWindow),
    ensures
        ret is Acquired ==> step_enabled(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Write, token: ret->Acquired_0.view().lock_id(), control: LockControl::DynamicProcess(requested) }),
        ret is Acquired ==> step_apply(st, cpu, SectionStep::Acquire { obj, mode: TypedLockMode::Write, token: ret->Acquired_0.view().lock_id(), control: LockControl::DynamicProcess(requested) })
            == st.with_cell(obj, lock_image(new, v_new)),
        ret is Killed ==> step_enabled(st, cpu, SectionStep::AcquireRefused { obj, refusal: Refusal::Killed }),
        ret is Killed ==> step_apply(st, cpu, SectionStep::AcquireRefused { obj, refusal: Refusal::Killed }) == st.with_cell(obj, lock_image(new, v_new)),
        ret is DepthConflict ==> step_enabled(st, cpu, SectionStep::AcquireRefused { obj, refusal: Refusal::DepthConflict { requested, observed_owner: ret->DepthConflict_observed_owner } }),
        ret is DepthConflict ==> step_apply(st, cpu, SectionStep::AcquireRefused { obj, refusal: Refusal::DepthConflict { requested, observed_owner: ret->DepthConflict_observed_owner } })
            == st.with_cell(obj, lock_image(new, v_new)),
{
    if !(ret is Acquired) { assert(st.objs.insert(obj, lock_image(new, v_new)) =~= st.objs); }
}

/// The `ret is None` arm of `wlock_unless_killed`, `rlock_unless_killed`, `try_wlock_and_mark_kill` and
/// `try_wlock_dynamic_and_mark_kill` (`locked_map.rs`): `being_killed()` and the cell unchanged. It is
/// `AcquireRefused { Killed }`.
pub proof fn unless_killed_refusal_implies_refused_killed_step<T, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>,
    st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        old.being_killed(),
        new == old,
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
    ensures
        step_enabled(st, cpu, SectionStep::AcquireRefused { obj, refusal: Refusal::Killed }),
        step_apply(st, cpu, SectionStep::AcquireRefused { obj, refusal: Refusal::Killed }) == st.with_cell(obj, lock_image(new, v_new)),
{
    assert(st.objs.insert(obj, lock_image(new, v_new)) =~= st.objs);
}

/// The `ret is Some` arm of `LockedMap::try_wlock_and_mark_kill` and `try_wlock_dynamic_and_mark_kill` (`locked_map.rs`),
/// cell clauses verbatim, is `AcquireAndMark`. `lctx` is the final context, whose `thread_id()` the call keeps. Extra
/// premise: `!(obj is PageTableWindow)`.
pub proof fn try_wlock_and_mark_kill_ensures_implies_acquire_and_mark_step<T: LockInvTrait, ROT, GhostT, I>(old: LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>,
    new: LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>, lctx: LocalContext, lock_perm: LockPerm, killer_info: KillerInfo, st: SectionState<KernelObjId, KernelObjValue>,
    obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        !old.being_killed(),
        !old.locked(),
        new.being_killed(),
        new.killer_info() == Some(killer_info),
        new.locking_thread() == (RwLockState::Write { thread_id: lctx.thread_id(), lock_id: lock_perm.lock_id() }),
        new.inv(),
        new.view() == old.view(),
        new.view_rodata() == old.view_rodata(),
        new.view_ghost() == old.view_ghost(),
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == lctx.thread_id(),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
        !(obj is PageTableWindow),
    ensures
        step_enabled(st, cpu, SectionStep::AcquireAndMark { obj, token: lock_perm.lock_id(), killer: killer_info }),
        step_apply(st, cpu, SectionStep::AcquireAndMark { obj, token: lock_perm.lock_id(), killer: killer_info }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

// ---------------------------------------------------------------- release

/// `wunlock`, `has_kill_state_wunlock`, `wunlock_sti` (`wunlock_ensures`, with the caller's write hold from their
/// `requires`) is `Release { dynamic: false }`. Extra premise: `obj is PageTable ==> no_child_held_by(st, obj, cpu)`
/// from `wunlock_pagetable`'s window-map clause; for every other family no object has `obj` as its parent.
pub proof fn wunlock_ensures_implies_release_step<T: LockInvTrait, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        wunlock_ensures(old, new),
        old.wlocked_by(&lctx),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
        obj is PageTable ==> no_child_held_by(st, obj, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::Release { obj, dynamic: false }),
        step_apply(st, cpu, SectionStep::Release { obj, dynamic: false }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `runlock`, `has_kill_state_runlock` (`runlock_ensures`, with the caller's read hold from their `requires`) is
/// `Release { dynamic: false }`. Extra premise: `obj is PageTable ==> no_child_held_by(st, obj, cpu)` from
/// `runlock_pagetable`'s window-map clause.
pub proof fn runlock_ensures_implies_release_step<T: LockInvTrait, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        runlock_ensures(old, new, lctx.thread_id()),
        old.rlocked_by(&lctx),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
        obj is PageTable ==> no_child_held_by(st, obj, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::Release { obj, dynamic: false }),
        step_apply(st, cpu, SectionStep::Release { obj, dynamic: false }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `l2_entry_unlock` (`window_wunlock_ensures`, with the write hold from its `requires`) is `Release { dynamic: false }`
/// of a window.
pub proof fn window_wunlock_ensures_implies_release_step(old: L2EntryLock, new: L2EntryLock, lctx: LocalContext, lp: LockPerm, st: SectionState<KernelObjId, KernelObjValue>,
    obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        window_wunlock_ensures(old, new),
        old.locking_thread() == (RwLockState::Write { thread_id: lctx.thread_id(), lock_id: lp.lock_id() }),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == window_image(old, v_old),
        v_new == v_old,
        obj is PageTableWindow,
    ensures
        step_enabled(st, cpu, SectionStep::Release { obj, dynamic: false }),
        step_apply(st, cpu, SectionStep::Release { obj, dynamic: false }) == st.with_cell(obj, window_image(new, v_new)),
{
}

/// `dynamic_wunlock` (`dynamic_wunlock_ensures`, with the write hold from its `requires`) is `Release { dynamic: true }`.
/// Extra premises: `!(obj is PageTable)` (dynamic locks are processes); `!old.being_killed()` from its `requires`, with
/// `K` (process locks have kill state) so that it excludes a `Killed` control.
pub proof fn dynamic_wunlock_ensures_implies_release_step<T: LockInvTrait, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>,
    new: LockCell<T, ROT, GhostT, K, I>, lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue,
    v_new: KernelObjValue)
    requires
        dynamic_wunlock_ensures(old, new),
        old.wlocked_by(&lctx),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
        !(obj is PageTable),
        K,
        !old.being_killed(),
    ensures
        step_enabled(st, cpu, SectionStep::Release { obj, dynamic: true }),
        step_apply(st, cpu, SectionStep::Release { obj, dynamic: true }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `downgrade` (`downgrade_ensures`, with the write hold from its `requires`) is `Downgrade`. One `lctx` stands for the
/// old and the final context, whose `thread_id()` agree by `downgrade_lctx_ensures`.
pub proof fn downgrade_ensures_implies_downgrade_step<T: LockInvTrait, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>,
    lctx: LocalContext, old_perm: LockPerm, new_perm: LockPerm, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue,
    v_new: KernelObjValue)
    requires
        downgrade_ensures(old, new, &lctx, old_perm, new_perm),
        old.wlocked_by(&lctx),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
    ensures
        step_enabled(st, cpu, SectionStep::Downgrade { obj, token: old_perm.lock_id() }),
        step_apply(st, cpu, SectionStep::Downgrade { obj, token: old_perm.lock_id() }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

// ---------------------------------------------------------------- kill marks

/// `LockedMap::mark_kill` (`locked_map.rs`, cell clauses of its `requires` and `ensures` verbatim) is `MarkKill`. Its
/// `ensures` does not pin the mark to its `killer_info` argument, so the step's killer is the post-state's.
pub proof fn mark_kill_ensures_implies_mark_kill_step<T, ROT, GhostT, I>(old: LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>, new: LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        old.wlocked_by(&lctx),
        !old.being_killed(),
        new.being_killed(),
        new.locking_thread() == old.locking_thread(),
        new.is_init() == old.is_init(),
        new.view() == old.view(),
        new.view_rodata() == old.view_rodata(),
        new.view_ghost() == old.view_ghost(),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
    ensures
        step_enabled(st, cpu, SectionStep::MarkKill { obj, killer: new.killer_info_from_control()->Some_0 }),
        step_apply(st, cpu, SectionStep::MarkKill { obj, killer: new.killer_info_from_control()->Some_0 }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `LockedArray::unkill` (`lock_array.rs`, cell clauses of its `requires` and `ensures` verbatim) is `Unkill`. Contract
/// gap: its `ensures` states neither `new.control()` nor `new.view()`, so `new.control() == LockControl::Clear` and
/// `v_new == v_old` are premises that no kernel contract supplies.
pub proof fn unkill_ensures_implies_unkill_step(old: LockCell<Cpu, (), Option<CpuId>, HAS_KILL_STATE>, new: LockCell<Cpu, (), Option<CpuId>, HAS_KILL_STATE>,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        old.wlocked_by(&lctx),
        old.being_killed(),
        !new.being_killed(),
        new.locking_thread() == old.locking_thread(),
        new.is_init() == old.is_init(),
        new.view_rodata() == old.view_rodata(),
        new.view_ghost() == old.view_ghost(),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        new.control() == LockControl::Clear,
        v_new == v_old,
    ensures
        step_enabled(st, cpu, SectionStep::Unkill { obj }),
        step_apply(st, cpu, SectionStep::Unkill { obj }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

// ---------------------------------------------------------------- payload access

/// `LockCell::borrow` (`lock_cell.rs`, `requires` verbatim; `ret == self.view()`) is `Read`. Extra premise:
/// `lp.thread_id() == cpu`, the caller's own token (every acquire contract states `lock_perm.thread_id() ==
/// lctx.thread_id()`).
pub proof fn borrow_ensures_implies_read_step<T, ROT, GhostT, const K: bool, I>(cell: LockCell<T, ROT, GhostT, K, I>, lp: LockPerm,
    st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v: KernelObjValue)
    requires
        cell.is_init(),
        lp.state() is WriteLock ==> cell.write_lock_perm_match(&lp),
        lp.state() is ReadLock ==> cell.read_lock_perm_match(&lp),
        lp.thread_id() == cpu,
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(cell, v),
    ensures
        step_enabled(st, cpu, SectionStep::Read { obj }),
        step_apply(st, cpu, SectionStep::Read { obj }) == st,
        step_observes(st, cpu, SectionStep::Read { obj }) == Observation::Value(v),
{
}

/// `LockedMap::take` (`take_ensures`, with the write hold from its `requires`) is `Read`.
pub proof fn take_ensures_implies_read_step<T, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>, lctx: LocalContext,
    st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        take_ensures(old, new),
        old.wlocked_by(&lctx),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
    ensures
        step_enabled(st, cpu, SectionStep::Read { obj }),
        step_apply(st, cpu, SectionStep::Read { obj }) == st.with_cell(obj, lock_image(new, v_new)),
        step_observes(st, cpu, SectionStep::Read { obj }) == Observation::Value(v_old),
{
    assert(st.objs.insert(obj, lock_image(new, v_new)) =~= st.objs);
}

/// `LockCell::borrow_mut` over the borrow's lifetime (`lock_cell.rs`, its `requires` hold and the cell clauses of its
/// `ensures` verbatim) is `Write` of the final value.
pub proof fn borrow_mut_ensures_implies_write_step<T, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        old.wlocked_by(&lctx),
        new.is_init(),
        new.wlocked_by(&lctx),
        new.view_rodata() == old.view_rodata(),
        new.view_ghost() == old.view_ghost(),
        new.locking_thread() == old.locking_thread(),
        new.control() == old.control(),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
    ensures
        step_enabled(st, cpu, SectionStep::Write { obj, value: v_new }),
        step_apply(st, cpu, SectionStep::Write { obj, value: v_new }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `LockedMap::put` (`put_ensures`, with the write hold from its `requires`) is `Write`.
pub proof fn put_ensures_implies_write_step<T, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>, v: T,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        put_ensures(old, new, v),
        old.wlocked_by(&lctx),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
    ensures
        step_enabled(st, cpu, SectionStep::Write { obj, value: v_new }),
        step_apply(st, cpu, SectionStep::Write { obj, value: v_new }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `l2_entry_store_release` (`l2_entry_lock_t.rs`, entry clauses of its `ensures` verbatim) is `Write` of the window.
/// Extra premise: `write_covered(st, obj, cpu)`, from `l2_entry_set_published_locked`'s
/// `locking_thread() == Write { thread_id: lp.thread_id(), .. }` with the caller's own token, or for
/// `l2_entry_set_published_unlocked` from its caller's write hold of the table.
pub proof fn l2_entry_store_release_ensures_implies_write_step(old: L2EntryLock, new: L2EntryLock, w: usize, st: SectionState<KernelObjId, KernelObjValue>,
    obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        new.view() == usize2page_entry(w),
        new.locking_thread() == old.locking_thread(),
        new.l1() == old.l1(),
        st.objs.dom().contains(obj),
        st.objs[obj] == window_image(old, v_old),
        write_covered(st, obj, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::Write { obj, value: v_new }),
        step_apply(st, cpu, SectionStep::Write { obj, value: v_new }) == st.with_cell(obj, window_image(new, v_new)),
{
}

// ---------------------------------------------------------------- map membership and ghost

/// `LockedMap::insert_with_perm` (`locked_map.rs`; `cell` is `perm.value()`, `new` the inserted entry; cell clauses of
/// its `requires` and `ensures` verbatim) is `Insert`. Extra premises: `!st.objs.dom().contains(obj)`, the image of its
/// `old(self).dom().contains(key) == false`; the hold of a window's table, which the callers that insert a window hold.
pub proof fn insert_with_perm_ensures_implies_insert_step<T, ROT, GhostT, const K: bool, I>(cell: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_new: KernelObjValue)
    requires
        cell.is_init(),
        cell.being_killed() == false,
        cell.wlocked_by(&lctx),
        new.is_init(),
        new.view() == cell.view(),
        new.view_rodata() == cell.view_rodata(),
        new.view_ghost() == cell.view_ghost(),
        new.control() == cell.control(),
        new.locking_thread() == cell.locking_thread(),
        cpu == lctx.thread_id(),
        !st.objs.dom().contains(obj),
        obj.parent() is Some ==> held_by(st, obj.parent()->Some_0, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::Insert { obj, cell: lock_image(new, v_new) }),
        step_apply(st, cpu, SectionStep::Insert { obj, cell: lock_image(new, v_new) }) == st.with_cell(obj, lock_image(new, v_new)),
{
}

/// `LockedMap::remove_with_perm` and `UnLockedMap::remove_with_perm` of one nested lock cell is `Remove`. Premise
/// `lock_free_or_write_held_by(old.locking_thread(), Some(lctx.thread_id()))`: for `LockedMap` from its `requires`
/// `wlocked_by(lctx)`, for `UnLockedMap` the instance at this cell of its `requires`
/// `nested_locks_free_or_write_held_by(Some(lctx.thread_id()))`. Extra premise:
/// `obj is PageTable ==> no_child_held_by(st, obj, cpu)`, from `remove_pagetable_and_reclaim_4k_page_perms`'s
/// `page_closure() =~= set![cr3]` (the table's window half is gone); for every other family no object has `obj` as its
/// parent.
pub proof fn remove_with_perm_ensures_implies_remove_step<T, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, lctx: LocalContext,
    st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue)
    requires
        lock_free_or_write_held_by(old.locking_thread(), Some(lctx.thread_id())),
        cpu == lctx.thread_id(),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        obj is PageTable ==> no_child_held_by(st, obj, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::Remove { obj }),
        step_apply(st, cpu, SectionStep::Remove { obj }) == (SectionState { objs: st.objs.remove(obj), ..st }),
{
}

/// `update_ghost` (`update_ghost_ensures`) is `Ghost`.
pub proof fn update_ghost_ensures_implies_ghost_step<T, ROT, GhostT, const K: bool, I>(old: LockCell<T, ROT, GhostT, K, I>, new: LockCell<T, ROT, GhostT, K, I>,
    new_ghost: GhostT, st: SectionState<KernelObjId, KernelObjValue>, obj: KernelObjId, cpu: CpuId, v_old: KernelObjValue, v_new: KernelObjValue)
    requires
        update_ghost_ensures(old, new, new_ghost),
        st.objs.dom().contains(obj),
        st.objs[obj] == lock_image(old, v_old),
        v_new == v_old,
    ensures
        step_enabled(st, cpu, SectionStep::<KernelObjId, KernelObjValue>::Ghost),
        step_apply(st, cpu, SectionStep::<KernelObjId, KernelObjValue>::Ghost) == st.with_cell(obj, lock_image(new, v_new)),
{
    assert(st.objs.insert(obj, lock_image(new, v_new)) =~= st.objs);
}

// ---------------------------------------------------------------- cr3/pcid word

/// `TrustedAtomicUsize::load` is `WordLoad`. `TrustedAtomicUsize` is private to the kernel crate
/// (`mod cpu_hw_cr3_pcid_cells_t` is not public), so the lemma takes its exported wrapper `AtomicPcidCr3::load`
/// (`atomic_pcid_cr3.rs`, `requires` and `ret == self.view()` verbatim), whose word is the projected
/// `view().0 | view().1` (`kernel_k_word`). Extra premise: `entry is Some ==> write_held_by(st,
/// entry->Some_0, cpu)`, from `load_hw_cr3_pcid`'s covered-reading clause (the caller write-holds
/// `PcidNeedFlush(cpu_id, current_pcid)`).
pub proof fn trusted_atomic_load_ensures_implies_word_load_step(word: AtomicPcidCr3, cpu_id: CpuId, ret: (PageTableRoot, Pcid), lctx: LocalContext,
    st: SectionState<KernelObjId, KernelObjValue>, cpu: CpuId, entry: Option<KernelObjId>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        word.owner_cpu() == cpu_id,
        ret == word.view(),
        cpu == lctx.thread_id(),
        st.words.dom().contains(cpu_id),
        st.words[cpu_id] == word.view().0 | word.view().1,
        entry is Some ==> write_held_by(st, entry->Some_0, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::WordLoad { word: cpu_id, entry }),
        step_apply(st, cpu, SectionStep::WordLoad { word: cpu_id, entry }) == st,
        step_observes(st, cpu, SectionStep::WordLoad { word: cpu_id, entry }) == Observation::<KernelObjValue>::Word(ret.0 | ret.1),
{
}

/// `TrustedAtomicUsize::store` is `WordStore`; as for the load, the lemma takes the exported wrapper
/// `AtomicPcidCr3::store` (`atomic_pcid_cr3.rs`, `requires` and `ensures` verbatim). Extra premise:
/// `entry is Some ==> write_held_by(st, entry->Some_0, cpu)`, from the needflush entry that a store entering a flushable
/// PCID runs under (`switch_to_thread`); a store that leaves a PCID takes `entry == None`.
pub proof fn trusted_atomic_store_ensures_implies_word_store_step(old: AtomicPcidCr3, new: AtomicPcidCr3, cpu_id: CpuId, cr3: PageTableRoot, pcid: Pcid,
    lctx: LocalContext, st: SectionState<KernelObjId, KernelObjValue>, cpu: CpuId, entry: Option<KernelObjId>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        page_ptr_valid(cr3),
        pcid_valid(pcid),
        old.owner_cpu() == cpu_id,
        cpu_id == lctx.cpu_id(),
        new.inv(),
        new.view() == (cr3, pcid),
        new.owner_cpu() == old.owner_cpu(),
        cpu == lctx.thread_id(),
        st.words.dom().contains(cpu_id),
        entry is Some ==> write_held_by(st, entry->Some_0, cpu),
    ensures
        step_enabled(st, cpu, SectionStep::WordStore { word: cpu_id, value: cr3 | pcid, entry }),
        step_apply(st, cpu, SectionStep::WordStore { word: cpu_id, value: cr3 | pcid, entry })
            == (SectionState { words: st.words.insert(cpu_id, new.view().0 | new.view().1), ..st }),
{
}
}
