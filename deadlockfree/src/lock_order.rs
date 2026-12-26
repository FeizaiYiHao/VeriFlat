//! Lock-order deadlock freedom on the kernel's own `KernelK` and `LocalContext`.
//!
//! `kernel_obj_lock_id` per family (arm; locker whose `lock_id_acyclic` check uses it, under
//! `src/kernel/implementation/locker_unlocker/`; a waiter's wanted id against the K id):
//! - Page `pg_arr.lock_id_by_index`, `wlock_page`, `=` (for a mapped page see the guard lemmas below)
//! - Cpu `cpu_arr.lock_id_by_index`, `wlock_own_cpu`, `wlock_cpu`, `wlock_off_cpu`, `=`
//! - PcidNeedFlush `pcid_needflush.lock_id_by_index`, `wlock_pcid_needflush`, `=`
//! - CpuOfflineFlag `cpu_offline_mp[f].flags.lock_id_by_index`, `wlock_cpu_offline_flag`, `=`
//! - PcidCounter `pcid_counter_lock_id` (one id per PCID, the same in every counter table), `wlock_pcid_counter`, `=`
//! - Container `ctn_mp.lock_id_by_key`, `wlock_container_unless_killed` and `try_wlock_container_and_mark_kill`
//!   (`dynamic_container_lock_id` of the requested owner), `<=`: a waiter spins only on a holder whose recorded owner is
//!   at or above the requested one (`dynamic_wlock` in `src/locks/lock_inner_t.rs`)
//! - Process / Thread / Endpoint / PcidAllocator / CpuSet / PageTable / IommuTable `*_mp.lock_id_by_key`,
//!   `wlock_process_unless_killed`, `wlock_thread_unless_killed` and `wlock_current_running_thread_unless_killed`,
//!   `wlock_endpoint`, `wlock_pcid_allocator`, `wlock_cpu_set` (and `rlock_cpu_set_unless_killed`, unmarked sets only),
//!   `wlock_pagetable`, `wlock_iommu_table`, `=`
//! - SchedulerShard `sched_mp[s].shards.lock_id_by_index`, `wlock_scheduler_shard`, `=`
//! - PageTableWindow `window_lock_id_of`, `lock_pagetable_window` and `lock_window`
//!   (`src/pagetable_concurrent/pagetable_concurrent_lock.rs`, `window_lock_id` of the same window), `=`
//! - IommuRootTable `irt.lock_id()`, `wlock_iommu_root_table`, `=`
//! - Allocator quota / cache / global pool per size `allc_*_mp[a].{quota.lock_id(), cpu_caches.lock_id_by_index,
//!   global_pool.lock_id()}`, `wlock_allocator_quota_*`, `wlock_allocator_cache_*`,
//!   `wlock_allocator_global_pool_*`, `=`
//!
//! What these theorems leave to the TCB or to written argument is listed in the crate docs (`lib.rs`).
use vstd::prelude::*;
use crate::*;

verus! {
/// The owner order is transitive.
pub proof fn lock_owner_id_gt_transitive(a: LockOwnerId, b: LockOwnerId, c: LockOwnerId)
    requires
        a > b,
        b > c,
    ensures
        a > c,
{}

/// The lock order is transitive; the minor case inducts on the common prefix of the three minors.
pub proof fn lock_id_gt_transitive(a: LockId, b: LockId, c: LockId)
    requires
        a > b,
        b > c,
    ensures
        a > c,
    decreases c.minor.len(),
{
    reveal_with_fuel(lock_minor_lt, 2);
    if a.ctn_owner != b.ctn_owner && b.ctn_owner != c.ctn_owner { lock_owner_id_gt_transitive(a.ctn_owner, b.ctn_owner, c.ctn_owner); }
    else if a.ctn_owner == b.ctn_owner && b.ctn_owner == c.ctn_owner && a.prc_owner != b.prc_owner && b.prc_owner != c.prc_owner { lock_owner_id_gt_transitive(a.prc_owner, b.prc_owner, c.prc_owner); }
    else if a.ctn_owner == b.ctn_owner && b.ctn_owner == c.ctn_owner && a.prc_owner == b.prc_owner && b.prc_owner == c.prc_owner && a.major == b.major && b.major == c.major
        && c.minor.len() > 1 && b.minor.len() > 1 && c.minor[0] == b.minor[0] && b.minor[0] == a.minor[0] {
        lock_id_gt_transitive(LockId { minor: a.minor.skip(1), ..a }, LockId { minor: b.minor.skip(1), ..b }, LockId { minor: c.minor.skip(1), ..c });
    }
}

/// The ordering id `krnl` gives lock object `obj`: in each arm the id the blocking lock primitive of that family checks
/// `lock_id_acyclic` against.
pub open spec fn kernel_obj_lock_id(krnl: &KernelK, obj: KernelObjId) -> LockId {
    match obj {
        KernelObjId::Page(pg_idx) => krnl.pg_arr.lock_id_by_index(pg_idx),
        KernelObjId::Cpu(cpu_id) => krnl.cpu_arr.lock_id_by_index(cpu_id),
        KernelObjId::PcidNeedFlush(cpu_id, pcid) => krnl.pcid_needflush.lock_id_by_index(cpu_id, pcid),
        KernelObjId::CpuOfflineFlag(flags_ptr, cpu_id) => krnl.cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id),
        KernelObjId::PcidCounter(_, pcid) => pcid_counter_lock_id(pcid),
        KernelObjId::Container(ctn_ptr) => krnl.ctn_mp.lock_id_by_key(ctn_ptr),
        KernelObjId::Process(prc_ptr) => krnl.prc_mp.lock_id_by_key(prc_ptr),
        KernelObjId::Thread(thrd_ptr) => krnl.thrd_mp.lock_id_by_key(thrd_ptr),
        KernelObjId::Endpoint(ep_ptr) => krnl.edp_mp.lock_id_by_key(ep_ptr),
        KernelObjId::SchedulerShard(sched_ptr, cpu_id) => krnl.sched_mp.spec_index(sched_ptr).shards.lock_id_by_index(cpu_id),
        KernelObjId::PcidAllocator(allc_ptr) => krnl.pcid_allc_mp.lock_id_by_key(allc_ptr),
        KernelObjId::CpuSet(cpu_set_ptr) => krnl.cpu_set_mp.lock_id_by_key(cpu_set_ptr),
        KernelObjId::PageTable(pagetable_ptr) => krnl.pt_mp.lock_id_by_key(pagetable_ptr),
        KernelObjId::PageTableWindow(root, w) => window_lock_id_of(root, w),
        KernelObjId::IommuTable(iommu_table_ptr) => krnl.it_mp.lock_id_by_key(iommu_table_ptr),
        KernelObjId::IommuRootTable(_) => krnl.irt.lock_id(),
        KernelObjId::AllocatorQuota(PageSize::SZ4k, alloc_ptr) => krnl.allc_4k_mp.spec_index(alloc_ptr).quota.lock_id(),
        KernelObjId::AllocatorQuota(PageSize::SZ2m, alloc_ptr) => krnl.allc_2m_mp.spec_index(alloc_ptr).quota.lock_id(),
        KernelObjId::AllocatorQuota(PageSize::SZ1g, alloc_ptr) => krnl.allc_1g_mp.spec_index(alloc_ptr).quota.lock_id(),
        KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr, cpu_id) => krnl.allc_4k_mp.spec_index(alloc_ptr).cpu_caches.lock_id_by_index(cpu_id),
        KernelObjId::AllocatorCache(PageSize::SZ2m, alloc_ptr, cpu_id) => krnl.allc_2m_mp.spec_index(alloc_ptr).cpu_caches.lock_id_by_index(cpu_id),
        KernelObjId::AllocatorCache(PageSize::SZ1g, alloc_ptr, cpu_id) => krnl.allc_1g_mp.spec_index(alloc_ptr).cpu_caches.lock_id_by_index(cpu_id),
        KernelObjId::AllocatorGlobalPool(PageSize::SZ4k, alloc_ptr) => krnl.allc_4k_mp.spec_index(alloc_ptr).global_pool.lock_id(),
        KernelObjId::AllocatorGlobalPool(PageSize::SZ2m, alloc_ptr) => krnl.allc_2m_mp.spec_index(alloc_ptr).global_pool.lock_id(),
        KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, alloc_ptr) => krnl.allc_1g_mp.spec_index(alloc_ptr).global_pool.lock_id(),
    }
}

/// A context aligned with `krnl` records, for every object it holds, the id `krnl` gives that object.
pub proof fn aligned_held_entry_implies_recorded_id_is_kernel_obj_lock_id(krnl: &KernelK, lctx: &LocalContext, obj: KernelObjId)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        lctx.typed_lock_entry(obj) is Some,
    ensures lctx.typed_lock_entry(obj)->Some_0.lock_id == kernel_obj_lock_id(krnl, obj),
{
    match obj {
        KernelObjId::Page(_) | KernelObjId::Cpu(_) => { reveal(LockedArray::typed_lock_map_aligned); },
        KernelObjId::PcidNeedFlush(_, _) => { reveal(LockedArray2D::typed_lock_map_aligned); },
        KernelObjId::CpuOfflineFlag(_, _) => { reveal(UnLockedMap::typed_flag_lock_map_aligned); },
        KernelObjId::PcidCounter(_, _) => { reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned); },
        KernelObjId::Container(ctn_ptr) => { container_objects_wf_implies_map_perms_wf(krnl.ctn_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.ctn_mp.perms_wf_implies_lock_id_by_key_at(ctn_ptr); },
        KernelObjId::Process(prc_ptr) => { process_objects_wf_implies_map_perms_wf(krnl.prc_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.prc_mp.perms_wf_implies_lock_id_by_key_at(prc_ptr); },
        KernelObjId::Thread(thrd_ptr) => { thread_objects_wf_implies_map_perms_wf(krnl.thrd_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr); },
        KernelObjId::Endpoint(ep_ptr) => { endpoint_objects_wf_implies_map_perms_wf(krnl.edp_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.edp_mp.perms_wf_implies_lock_id_by_key_at(ep_ptr); },
        KernelObjId::SchedulerShard(_, _) => { reveal(UnLockedMap::typed_shard_lock_map_aligned); },
        KernelObjId::PcidAllocator(allc_ptr) => { pcid_allocator_objects_wf_implies_map_perms_wf(krnl.pcid_allc_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.pcid_allc_mp.perms_wf_implies_lock_id_by_key_at(allc_ptr); },
        KernelObjId::CpuSet(cpu_set_ptr) => { cpu_set_objects_wf_implies_map_perms_wf(krnl.cpu_set_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.cpu_set_mp.perms_wf_implies_lock_id_by_key_at(cpu_set_ptr); },
        KernelObjId::PageTable(pagetable_ptr) => { pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.pt_mp.perms_wf_implies_lock_id_by_key_at(pagetable_ptr); },
        KernelObjId::PageTableWindow(_, _) => { reveal(pagetable_window_typed_lock_map_aligned); },
        KernelObjId::IommuTable(iommu_table_ptr) => { iommu_table_objects_wf_implies_map_perms_wf(krnl.it_mp); reveal(LockedMap::typed_lock_map_aligned); krnl.it_mp.perms_wf_implies_lock_id_by_key_at(iommu_table_ptr); },
        KernelObjId::IommuRootTable(_) => { reveal(iommu_root_table_typed_lock_map_aligned); },
        KernelObjId::AllocatorQuota(_, _) => { reveal(UnLockedMap::typed_quota_lock_map_aligned); },
        KernelObjId::AllocatorCache(_, _, _) => { reveal(UnLockedMap::typed_cache_lock_map_aligned); },
        KernelObjId::AllocatorGlobalPool(_, _) => { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); },
    }
}

/// One waits-for edge: when a waiter wants `obj` at an id not above the id `krnl` gives it, and a holder of `obj` aligned
/// with `krnl` wants `holder_want` under `lock_id_acyclic`, the holder's wanted id is strictly above the waiter's.
pub proof fn aligned_holder_of_ordered_want_implies_holder_want_above(krnl: &KernelK, holder: &LocalContext, obj: KernelObjId, want: LockId, holder_want: LockId)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, holder),
        holder.typed_lock_entry(obj) is Some,
        want.spec_le(kernel_obj_lock_id(krnl, obj)),
        holder.lock_id_acyclic(holder_want),
    ensures holder_want.spec_gt(want),
{
    aligned_held_entry_implies_recorded_id_is_kernel_obj_lock_id(krnl, holder, obj);
    assert(holder_want.spec_gt(kernel_obj_lock_id(krnl, obj))) by { reveal(LocalContext::lock_id_acyclic); };
    if want != kernel_obj_lock_id(krnl, obj) { lock_id_gt_transitive(holder_want, kernel_obj_lock_id(krnl, obj), want); }
}

/// A cpu aligned with `krnl` that holds the guard of the 4K leaf `va` of `pt` (the table write lock, or the leaf's
/// window write lock) wants that leaf's page at exactly the id `krnl` gives it. `index_valid` is needed because
/// `page_index2page_ptr` wraps, so the leaf's address alone does not fix `pg_idx`.
pub proof fn aligned_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id(krnl: &KernelK, lctx: &LocalContext,
    pt: RwLockPageTableRoot, va: VAddr, pg_idx: PageIndex)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        krnl.pt_mp.dom().contains(pt),
        va_4k_valid(va),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_4k().dom().contains(va),
        !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_4k().spec_index(va).is_io,
        index_valid(NUM_PAGES, pg_idx),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_4k().spec_index(va).addr == page_index2page_ptr(pg_idx),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pt, TypedLockMode::Write)
            || typed_lock_map_contains_mode(lctx.pagetable_window_lock_map(), (pt, window_of(va)), TypedLockMode::Write),
    ensures kernel_obj_lock_id(krnl, KernelObjId::Page(pg_idx)) == (LockId { ctn_owner: LockOwnerId::None, prc_owner: LockOwnerId::None, major: MAPPED_PAGE_LOCK_MAJOR, minor: seq![pg_idx] }),
{ mapped_4k_page_pagetable_wf_pagetable_at(krnl.pt_mp, krnl.pt_lower.view(), krnl.pg_arr, pt, va); }

/// As above for the 2M leaf `va` of `pt`, guarded by the table write lock or the leaf's window write lock.
pub proof fn aligned_2m_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id(krnl: &KernelK, lctx: &LocalContext,
    pt: RwLockPageTableRoot, va: VAddr, pg_idx: PageIndex)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        krnl.pt_mp.dom().contains(pt),
        va_2m_valid(va),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_2m().dom().contains(va),
        !whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_2m().spec_index(va).is_io,
        index_valid(NUM_PAGES, pg_idx),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_2m().spec_index(va).addr == page_index2page_ptr(pg_idx),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pt, TypedLockMode::Write)
            || typed_lock_map_contains_mode(lctx.pagetable_window_lock_map(), (pt, window_of(va)), TypedLockMode::Write),
    ensures kernel_obj_lock_id(krnl, KernelObjId::Page(pg_idx)) == (LockId { ctn_owner: LockOwnerId::None, prc_owner: LockOwnerId::None, major: MAPPED_PAGE_LOCK_MAJOR, minor: seq![pg_idx] }),
{ reveal(mapped_2m_page_pagetable_wf); }

/// As above for the 1G leaf `va` of `pt`, guarded by the table write lock.
pub proof fn aligned_1g_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id(krnl: &KernelK, lctx: &LocalContext,
    pt: RwLockPageTableRoot, va: VAddr, pg_idx: PageIndex)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        krnl.pt_mp.dom().contains(pt),
        va_1g_valid(va),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_1g().dom().contains(va),
        index_valid(NUM_PAGES, pg_idx),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pt).mapping_1g().spec_index(va).addr == page_index2page_ptr(pg_idx),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pt, TypedLockMode::Write),
    ensures kernel_obj_lock_id(krnl, KernelObjId::Page(pg_idx)) == (LockId { ctn_owner: LockOwnerId::None, prc_owner: LockOwnerId::None, major: MAPPED_PAGE_LOCK_MAJOR, minor: seq![pg_idx] }),
{ reveal(mapped_1g_page_pagetable_wf); }

/// As above for the 4K leaf `iova` of the IOMMU table `it`, guarded by the IOMMU table write lock.
pub proof fn aligned_iommu_leaf_guard_holder_implies_mapped_page_want_is_kernel_obj_lock_id(krnl: &KernelK, lctx: &LocalContext,
    it: RwLockPageTableRoot, iova: VAddr, pg_idx: PageIndex)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        krnl.it_mp.dom().contains(it),
        va_4k_valid(iova),
        krnl.it_mp.spec_index(it).view().mapping_4k().dom().contains(iova),
        index_valid(NUM_PAGES, pg_idx),
        krnl.it_mp.spec_index(it).view().mapping_4k().spec_index(iova).addr == page_index2page_ptr(pg_idx),
        typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), it, TypedLockMode::Write),
    ensures kernel_obj_lock_id(krnl, KernelObjId::Page(pg_idx)) == (LockId { ctn_owner: LockOwnerId::None, prc_owner: LockOwnerId::None, major: MAPPED_PAGE_LOCK_MAJOR, minor: seq![pg_idx] }),
{ page_mappings_iommu_table_wf_table_at(krnl.ctn_mp, krnl.prc_mp, krnl.it_mp, krnl.pg_arr, it, iova); }

/// No lock minor is below itself.
pub proof fn lock_minor_lt_self_implies_false(m: LockMinorId)
    ensures !lock_minor_lt(m, m),
    decreases m.len(),
{ if m.len() > 1 { lock_minor_lt_self_implies_false(m.skip(1)); } }

/// Two cpus aligned with one kernel state, each holding the lock the other waits for at an ordered id, contradict.
pub proof fn two_aligned_acquirers_with_ordered_wants_implies_no_wait_cycle(krnl: &KernelK, a: &LocalContext, b: &LocalContext, x: KernelObjId, y: KernelObjId,
    want_x: LockId, want_y: LockId)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, a),
        typed_lock_maps_aligned(krnl, b),
        a.lock_phase() is Acquire,
        b.lock_phase() is Acquire,
        b.typed_lock_entry(x) is Some,
        a.typed_lock_entry(y) is Some,
        want_x.spec_le(kernel_obj_lock_id(krnl, x)),
        want_y.spec_le(kernel_obj_lock_id(krnl, y)),
        a.lock_id_acyclic(want_x),
        b.lock_id_acyclic(want_y),
    ensures false,
{
    aligned_holder_of_ordered_want_implies_holder_want_above(krnl, b, x, want_x, want_y);
    aligned_holder_of_ordered_want_implies_holder_want_above(krnl, a, y, want_y, want_x);
    lock_id_gt_transitive(want_x, want_y, want_x);
    lock_minor_lt_self_implies_false(want_x.minor);
}

/// Along a chain of cpus aligned with `krnl`, where each cpu holds the lock the previous one wants at an ordered id, every
/// later cpu's wanted id is strictly above the first cpu's.
pub proof fn aligned_acquirer_chain_with_ordered_wants_implies_want_above_first(krnl: &KernelK, cpus: Seq<LocalContext>, objs: Seq<KernelObjId>,
    wants: Seq<LockId>, k: int)
    requires
        krnl.inv(),
        objs.len() == cpus.len(),
        wants.len() == cpus.len(),
        forall|i: int| #![trigger cpus[i]] 0 <= i < cpus.len() ==> typed_lock_maps_aligned(krnl, &cpus[i]),
        forall|i: int| #![trigger objs[i]] 0 <= i < cpus.len() ==> cpus[if i + 1 == cpus.len() { 0 } else { i + 1 }].typed_lock_entry(objs[i]) is Some,
        forall|i: int| #![trigger objs[i]] 0 <= i < cpus.len() ==> wants[i].spec_le(kernel_obj_lock_id(krnl, objs[i])),
        forall|i: int| #![trigger wants[i]] 0 <= i < cpus.len() ==> cpus[i].lock_id_acyclic(wants[i]),
        1 <= k < cpus.len(),
    ensures wants[k].spec_gt(wants[0]),
    decreases k,
{
    aligned_holder_of_ordered_want_implies_holder_want_above(krnl, &cpus[k], objs[k - 1], wants[k - 1], wants[k]);
    if k > 1 {
        aligned_acquirer_chain_with_ordered_wants_implies_want_above_first(krnl, cpus, objs, wants, k - 1);
        lock_id_gt_transitive(wants[k], wants[k - 1], wants[0]);
    }
}

/// A ring of cpus aligned with one kernel state, each holding the lock the previous one wants at an ordered id, contradicts.
pub proof fn aligned_acquirers_with_ordered_wants_implies_no_wait_cycle(krnl: &KernelK, cpus: Seq<LocalContext>, objs: Seq<KernelObjId>, wants: Seq<LockId>)
    requires
        krnl.inv(),
        cpus.len() >= 1,
        objs.len() == cpus.len(),
        wants.len() == cpus.len(),
        forall|i: int| #![trigger cpus[i]] 0 <= i < cpus.len() ==> typed_lock_maps_aligned(krnl, &cpus[i]),
        forall|i: int| #![trigger cpus[i]] 0 <= i < cpus.len() ==> cpus[i].lock_phase() is Acquire,
        forall|i: int| #![trigger objs[i]] 0 <= i < cpus.len() ==> cpus[if i + 1 == cpus.len() { 0 } else { i + 1 }].typed_lock_entry(objs[i]) is Some,
        forall|i: int| #![trigger objs[i]] 0 <= i < cpus.len() ==> wants[i].spec_le(kernel_obj_lock_id(krnl, objs[i])),
        forall|i: int| #![trigger wants[i]] 0 <= i < cpus.len() ==> cpus[i].lock_id_acyclic(wants[i]),
    ensures false,
{
    let last = cpus.len() - 1;
    aligned_holder_of_ordered_want_implies_holder_want_above(krnl, &cpus[0], objs[last], wants[last], wants[0]);
    if last > 0 {
        aligned_acquirer_chain_with_ordered_wants_implies_want_above_first(krnl, cpus, objs, wants, last);
        lock_id_gt_transitive(wants[0], wants[last], wants[0]);
    }
    lock_minor_lt_self_implies_false(wants[0].minor);
}

/// `a >= b > c >= d` implies `a > d`.
pub proof fn lock_id_ge_gt_ge_implies_gt(a: LockId, b: LockId, c: LockId, d: LockId)
    requires a.spec_ge(b), b.spec_gt(c), c.spec_ge(d),
    ensures a.spec_gt(d),
{
    if a != b { lock_id_gt_transitive(a, b, c); }
    if c != d { lock_id_gt_transitive(a, c, d); }
}

/// Edge `i` of a ring of cpus: the next cpu holds the object cpu `i` wants, at an ordered id, or waits for the same object at
/// the same id. As a trigger it keeps the chain below from instantiating the edge of `i + 1` from that of `i`.
pub open spec fn holder_or_same_want_edge(krnl: &KernelK, cpus: Seq<LocalContext>, objs: Seq<KernelObjId>, wants: Seq<LockId>, i: int) -> bool {
    let next = if i + 1 == cpus.len() { 0 } else { i + 1 };
    ||| cpus[next].typed_lock_entry(objs[i]) is Some && wants[i].spec_le(kernel_obj_lock_id(krnl, objs[i]))
    ||| objs[next] == objs[i] && wants[next] == wants[i]
}

/// Along a chain whose edges are holder edges or same-want edges (the next cpu waits for the same object at the same id,
/// as behind a per-cpu reader-lock writer that has not taken every slot), wanted ids never decrease.
pub proof fn aligned_acquirer_holder_or_same_want_chain_implies_want_at_or_above(krnl: &KernelK, cpus: Seq<LocalContext>, objs: Seq<KernelObjId>,
    wants: Seq<LockId>, j: int, k: int)
    requires
        krnl.inv(),
        objs.len() == cpus.len(),
        wants.len() == cpus.len(),
        forall|i: int| #![trigger cpus[i]] 0 <= i < cpus.len() ==> typed_lock_maps_aligned(krnl, &cpus[i]),
        forall|i: int| #![trigger holder_or_same_want_edge(krnl, cpus, objs, wants, i)] 0 <= i < cpus.len() ==> holder_or_same_want_edge(krnl, cpus, objs, wants, i),
        forall|i: int| #![trigger wants[i]] 0 <= i < cpus.len() ==> cpus[i].lock_id_acyclic(wants[i]),
        0 <= j <= k < cpus.len(),
    ensures wants[k].spec_ge(wants[j]),
    decreases k - j,
{
    if j < k {
        aligned_acquirer_holder_or_same_want_chain_implies_want_at_or_above(krnl, cpus, objs, wants, j, k - 1);
        assert(holder_or_same_want_edge(krnl, cpus, objs, wants, k - 1));
        if cpus[k].typed_lock_entry(objs[k - 1]) is Some && wants[k - 1].spec_le(kernel_obj_lock_id(krnl, objs[k - 1])) {
            aligned_holder_of_ordered_want_implies_holder_want_above(krnl, &cpus[k], objs[k - 1], wants[k - 1], wants[k]);
            if wants[k - 1] != wants[j] { lock_id_gt_transitive(wants[k], wants[k - 1], wants[j]); }
        }
    }
}

/// A ring of cpus aligned with one kernel state, where each cpu holds the lock the previous one wants at an ordered id or
/// waits for the same object at the same id, contradicts as soon as one edge, at `h`, is a holder edge.
pub proof fn aligned_acquirers_with_holder_or_same_want_edges_implies_no_wait_cycle(krnl: &KernelK, cpus: Seq<LocalContext>, objs: Seq<KernelObjId>,
    wants: Seq<LockId>, h: int)
    requires
        krnl.inv(),
        cpus.len() >= 1,
        objs.len() == cpus.len(),
        wants.len() == cpus.len(),
        forall|i: int| #![trigger cpus[i]] 0 <= i < cpus.len() ==> typed_lock_maps_aligned(krnl, &cpus[i]),
        forall|i: int| #![trigger cpus[i]] 0 <= i < cpus.len() ==> cpus[i].lock_phase() is Acquire,
        forall|i: int| #![trigger objs[i]] 0 <= i < cpus.len() ==> {
            ||| cpus[if i + 1 == cpus.len() { 0 } else { i + 1 }].typed_lock_entry(objs[i]) is Some && wants[i].spec_le(kernel_obj_lock_id(krnl, objs[i]))
            ||| objs[if i + 1 == cpus.len() { 0 } else { i + 1 }] == objs[i] && wants[if i + 1 == cpus.len() { 0 } else { i + 1 }] == wants[i]
        },
        forall|i: int| #![trigger wants[i]] 0 <= i < cpus.len() ==> cpus[i].lock_id_acyclic(wants[i]),
        0 <= h < cpus.len(),
        cpus[if h + 1 == cpus.len() { 0 } else { h + 1 }].typed_lock_entry(objs[h]) is Some,
        wants[h].spec_le(kernel_obj_lock_id(krnl, objs[h])),
    ensures false,
{
    let last = cpus.len() - 1;
    let next = if h + 1 == cpus.len() { 0 } else { h + 1 };
    aligned_holder_of_ordered_want_implies_holder_want_above(krnl, &cpus[next], objs[h], wants[h], wants[next]);
    assert forall|i: int| #![trigger holder_or_same_want_edge(krnl, cpus, objs, wants, i)] 0 <= i < cpus.len() implies holder_or_same_want_edge(krnl, cpus, objs, wants, i) by {};
    aligned_acquirer_holder_or_same_want_chain_implies_want_at_or_above(krnl, cpus, objs, wants, 0, h);
    if h < last {
        aligned_acquirer_holder_or_same_want_chain_implies_want_at_or_above(krnl, cpus, objs, wants, h + 1, last);
        if cpus[0].typed_lock_entry(objs[last]) is Some && wants[last].spec_le(kernel_obj_lock_id(krnl, objs[last])) {
            aligned_holder_of_ordered_want_implies_holder_want_above(krnl, &cpus[0], objs[last], wants[last], wants[0]);
        }
        lock_id_ge_gt_ge_implies_gt(wants[last], wants[h + 1], wants[h], wants[0]);
        lock_id_ge_gt_ge_implies_gt(wants[0], wants[last], wants[0], wants[0]);
    } else {
        lock_id_ge_gt_ge_implies_gt(wants[0], wants[0], wants[last], wants[0]);
    }
    lock_minor_lt_self_implies_false(wants[0].minor);
}
}
