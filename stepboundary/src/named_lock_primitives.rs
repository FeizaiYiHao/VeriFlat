//! Binds real lock methods to the full holdings relation at an invariant kernel entry.
//! Each executor operates on the same field and lock primitive as its kernel locker.
//! The entry invariant supplies cross-object facts such as a held thread's container membership.
//! A returned write permission authorizes the needflush ghost update within the section.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// The actual needflush writeback, with the entry preconditions of mark_pcid_needflush.
pub fn needflush_borrow_writeback_keeps_holdings(krnl: &mut KernelK, cpu_id: CpuId, pcid: Pcid, Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, cpu_id),
        pcid_valid(pcid),
        typed_lock_maps_aligned(old(krnl), lctx),
        typed_lock_map_contains_mode(lctx.pcid_needflush_lock_map(), (cpu_id, pcid), TypedLockMode::Write),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        lp.view().lock_id() == old(krnl).pcid_needflush.spec_index(cpu_id, pcid).locking_thread()->Write_lock_id,
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    assert(krnl.pcid_needflush.inv() && krnl.pcid_needflush.spec_index(cpu_id, pcid).is_init()) by {
        pcid_needflush_wf_implies_array_inv(krnl.pcid_needflush);
        pcid_needflush_wf_at(krnl.pcid_needflush, cpu_id, pcid);
    };
    let entry = krnl.pcid_needflush.borrow_mut_typed(cpu_id, pcid, Ghost(lctx.pcid_needflush_lock_map()), Tracked(lctx), lp);
    entry.set(true);
    assert(other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), lctx.thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Lifts the named write-acquire or write-release result for this KernelK field.
pub proof fn endpoint_write_lock_result_implies_holdings_kept(
    pre: KernelK, post: KernelK, key: RwLockEndpointPtr, actor: LocalContext, perm: Option<LockPerm>,
)
    requires
        pre.inv(),
        pre.ep_mp.dom().contains(key),
        post == (KernelK { ep_mp: post.ep_mp, ..pre }),
        pre.ep_mp.perms_wf(),
        post.ep_mp.perms_wf(),
        post.ep_mp.unchanged_except(&pre.ep_mp, key),
        (perm is Some && wlock_ensures(pre.ep_mp.spec_index(key), post.ep_mp.spec_index(key), pre.ep_mp.lock_id_by_key(key), &actor, perm->Some_0))
            || (pre.ep_mp.spec_index(key).wlocked_by(&actor) && wunlock_ensures(pre.ep_mp.spec_index(key), post.ep_mp.spec_index(key))),
    ensures
        other_threads_holdings_kept(pre, post, actor.thread_id()),
{
    assert(other_threads_holdings_kept(pre, post, actor.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor.thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Lifts the named write-acquire or write-release result for this KernelK field.
pub proof fn thread_write_lock_result_implies_holdings_kept(
    pre: KernelK, post: KernelK, key: RwLockThreadPtr, actor: LocalContext, perm: Option<LockPerm>,
)
    requires
        pre.inv(),
        pre.thrd_mp.dom().contains(key),
        post == (KernelK { thrd_mp: post.thrd_mp, ..pre }),
        pre.thrd_mp.perms_wf(),
        post.thrd_mp.perms_wf(),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, key),
        (perm is Some && wlock_ensures(pre.thrd_mp.spec_index(key), post.thrd_mp.spec_index(key), pre.thrd_mp.lock_id_by_key(key), &actor, perm->Some_0))
            || (pre.thrd_mp.spec_index(key).wlocked_by(&actor) && wunlock_ensures(pre.thrd_mp.spec_index(key), post.thrd_mp.spec_index(key)))
            || pre.thrd_mp.spec_index(key) == post.thrd_mp.spec_index(key),
    ensures
        other_threads_holdings_kept(pre, post, actor.thread_id()),
{
    assert(other_threads_holdings_kept(pre, post, actor.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor.thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Lifts the named write-acquire or write-release result for this KernelK field.
pub proof fn pcid_allocator_write_lock_result_implies_holdings_kept(
    pre: KernelK, post: KernelK, key: RwLockPcidAllocatorPtr, actor: LocalContext, perm: Option<LockPerm>,
)
    requires
        pre.inv(),
        pre.pcid_allc_mp.dom().contains(key),
        post == (KernelK { pcid_allc_mp: post.pcid_allc_mp, ..pre }),
        pre.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, key),
        (perm is Some && wlock_ensures(pre.pcid_allc_mp.spec_index(key), post.pcid_allc_mp.spec_index(key), pre.pcid_allc_mp.lock_id_by_key(key), &actor, perm->Some_0))
            || (pre.pcid_allc_mp.spec_index(key).wlocked_by(&actor) && wunlock_ensures(pre.pcid_allc_mp.spec_index(key), post.pcid_allc_mp.spec_index(key))),
    ensures
        other_threads_holdings_kept(pre, post, actor.thread_id()),
{
    assert(other_threads_holdings_kept(pre, post, actor.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor.thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Lifts the named write-acquire or write-release result for this KernelK field.
pub proof fn page_write_lock_result_implies_holdings_kept(
    pre: KernelK, post: KernelK, key: PageIndex, actor: LocalContext, perm: Option<LockPerm>,
)
    requires
        pre.inv(),
        index_valid(NUM_PAGES, key),
        post == (KernelK { pg_arr: post.pg_arr, ..pre }),
        post.pg_arr.unchanged_except(&pre.pg_arr, key),
        (perm is Some && wlock_ensures(pre.pg_arr.spec_index(key).view(), post.pg_arr.spec_index(key).view(), pre.pg_arr.lock_id_by_index(key), &actor, perm->Some_0))
            || (pre.pg_arr.spec_index(key).view().wlocked_by(&actor) && wunlock_ensures(pre.pg_arr.spec_index(key).view(), post.pg_arr.spec_index(key).view())),
    ensures
        other_threads_holdings_kept(pre, post, actor.thread_id()),
{
    assert(other_threads_holdings_kept(pre, post, actor.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor.thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Lifts the named write-acquire or write-release result for this KernelK field.
pub proof fn cpu_write_lock_result_implies_holdings_kept(
    pre: KernelK, post: KernelK, key: CpuId, actor: LocalContext, perm: Option<LockPerm>,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, key),
        post == (KernelK { cpu_arr: post.cpu_arr, ..pre }),
        post.cpu_arr.unchanged_except(&pre.cpu_arr, key),
        (perm is Some && wlock_ensures(pre.cpu_arr.spec_index(key).view(), post.cpu_arr.spec_index(key).view(), pre.cpu_arr.lock_id_by_index(key), &actor, perm->Some_0))
            || (pre.cpu_arr.spec_index(key).view().wlocked_by(&actor) && wunlock_ensures(pre.cpu_arr.spec_index(key).view(), post.cpu_arr.spec_index(key).view())),
    ensures
        other_threads_holdings_kept(pre, post, actor.thread_id()),
{
    assert(other_threads_holdings_kept(pre, post, actor.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(pre, actor.thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Runs the underlying wlock at an invariant kernel entry.
pub fn acquire_endpoint_cell_keeps_holdings(
    krnl: &mut KernelK, key: RwLockEndpointPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).ep_mp.perms_wf(),
        old(krnl).ep_mp.dom().contains(key),
        wlock_requires(old(krnl).ep_mp.spec_index(key), old(lctx)),
        old(lctx).lock_id_acyclic(LockId { container: old(krnl).ep_mp.spec_index(key).container_depth(), process: old(krnl).ep_mp.spec_index(key).process_depth(), major: old(krnl).ep_mp.spec_index(key).view().current_lock_major(), minor: seq![key] }),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.ep_mp.wlock(key, Tracked(&mut *lctx), Ghost(KernelObjId::Endpoint(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        endpoint_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, key, *lctx, Some(ret.view()));
    };
    ret
}

/// Runs the underlying wlock_unless_killed at an invariant kernel entry.
pub fn acquire_thread_cell_keeps_holdings(
    krnl: &mut KernelK, key: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).thrd_mp.dom().contains(key),
        !(old(krnl).thrd_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).thrd_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).thrd_mp.perms_wf(),
        wlock_requires(old(krnl).thrd_mp.spec_index(key), old(lctx)),
        !old(krnl).thrd_mp.spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).thrd_mp.lock_id_by_key(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.thrd_mp.wlock_unless_killed(key, Tracked(&mut *lctx), Ghost(KernelObjId::Thread(key)));
    if let Some(ref perm) = ret {
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
            thread_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, key, *lctx, Some(perm.view()));
        };
    } else {
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
            thread_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, key, *lctx, None);
        };
    }
    ret
}

/// Runs the underlying wlock at an invariant kernel entry.
pub fn acquire_pcid_allocator_cell_keeps_holdings(
    krnl: &mut KernelK, key: RwLockPcidAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).pcid_allc_mp.perms_wf(),
        old(krnl).pcid_allc_mp.dom().contains(key),
        wlock_requires(old(krnl).pcid_allc_mp.spec_index(key), old(lctx)),
        old(lctx).lock_id_acyclic(LockId { container: old(krnl).pcid_allc_mp.spec_index(key).container_depth(), process: old(krnl).pcid_allc_mp.spec_index(key).process_depth(), major: old(krnl).pcid_allc_mp.spec_index(key).view().current_lock_major(), minor: seq![key] }),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.pcid_allc_mp.wlock(key, Tracked(&mut *lctx), Ghost(KernelObjId::PcidAllocator(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        pcid_allocator_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, key, *lctx, Some(ret.view()));
    };
    ret
}

/// Runs the underlying wlock at an invariant kernel entry.
pub fn acquire_page_cell_keeps_holdings(
    krnl: &mut KernelK, index: PageIndex, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).pg_arr.inv(),
        0 <= index < NUM_PAGES,
        wlock_requires(old(krnl).pg_arr.spec_index(index).view(), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).pg_arr.lock_id_by_index(index)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.pg_arr.wlock(index, Tracked(&mut *lctx), Ghost(KernelObjId::Page(index)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        page_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, index, *lctx, Some(ret.view()));
    };
    ret
}

/// Runs the underlying wlock_unless_killed at an invariant kernel entry.
pub fn acquire_cpu_cell_keeps_holdings(
    krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().process_source() is Dynamic),
        wlock_requires(old(krnl).cpu_arr.spec_index(index).view(), old(lctx)),
        !old(krnl).cpu_arr.spec_index(index).view().being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).cpu_arr.lock_id_by_index(index)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_arr.wlock_unless_killed(index, Tracked(&mut *lctx), Ghost(KernelObjId::Cpu(index)));
    if let Some(ref perm) = ret {
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
            cpu_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, index, *lctx, Some(perm.view()));
        };
    } else {
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        };
    }
    ret
}

/// The successful remote CPU acquisition authorizes installing the actor's ghost ID.
pub fn acquire_cpu_cell_and_set_ghost_keeps_holdings(
    krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().process_source() is Dynamic),
        wlock_requires(old(krnl).cpu_arr.spec_index(index).view(), old(lctx)),
        !old(krnl).cpu_arr.spec_index(index).view().being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).cpu_arr.lock_id_by_index(index)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_arr.wlock_unless_killed(index, Tracked(&mut *lctx), Ghost(KernelObjId::Cpu(index)));
    if let Some(ref perm) = ret {
        krnl.cpu_arr.set_ghost(index, Ghost(Some(lctx.cpu_id())), Tracked(&*lctx), Tracked(perm.borrow()));
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
            reveal(other_threads_holdings_kept);
        };
    } else {
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        };
    }
    ret
}

/// Runs the underlying wlock at an invariant kernel entry.
pub fn acquire_needflush_cell_keeps_holdings(
    krnl: &mut KernelK, row: CpuId, col: Pcid, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).pcid_needflush.inv(),
        index_valid(NUM_CPUS, row),
        index_valid(PCID_MAX, col),
        wlock_requires(old(krnl).pcid_needflush.spec_index(row, col), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).pcid_needflush.lock_id_by_index(row, col)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.pcid_needflush.wlock(row, col, Tracked(&mut *lctx), Ghost(KernelObjId::PcidNeedFlush(row, col)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// The write holder returned by the underlying array acquisition authorizes the ghost update.
/// The original acquisition boundary requires the invariant; the intermediate ghost state need not satisfy it.
pub fn acquire_needflush_cell_and_set_ghost_keeps_holdings(
    krnl: &mut KernelK, row: CpuId, col: Pcid, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        index_valid(NUM_CPUS, row),
        index_valid(PCID_MAX, col),
        wlock_requires(old(krnl).pcid_needflush.spec_index(row, col), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).pcid_needflush.lock_id_by_index(row, col)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    assert(krnl.pcid_needflush.inv()) by { pcid_needflush_wf_implies_array_inv(krnl.pcid_needflush); };
    let ret = krnl.pcid_needflush.wlock(row, col, Tracked(&mut *lctx), Ghost(KernelObjId::PcidNeedFlush(row, col)));
    krnl.pcid_needflush.set_ghost(row, col, Ghost(Some(lctx.cpu_id())), Tracked(&*lctx), Tracked(ret.borrow()));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// A raw write to an unrelated field cannot restore a missing owner of an observer-held thread.
/// This conditional obstruction does not assert that the intermediate state is reachable.
pub proof fn missing_observer_thread_owner_implies_holdings_not_kept(
    pre: KernelK, post: KernelK, key: RwLockThreadPtr, observer: LockThreadId, actor: LockThreadId,
)
    requires
        observer != actor,
        pre.thrd_mp.dom().contains(key),
        pre.thrd_mp.spec_index(key).wlocked_by_thread(observer),
        !pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(key).view().owning_container),
        post.ctn_mp == pre.ctn_mp,
    ensures
        !other_threads_holdings_kept(pre, post, actor),
{
    assert(!other_threads_holdings_kept(pre, post, actor)) by { reveal(other_threads_holdings_kept); };
}

/// Executes the raw release using that primitive's existing physical write-permission requirements.
pub fn release_endpoint_cell_keeps_holdings(
    krnl: &mut KernelK, key: RwLockEndpointPtr, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).ep_mp.dom().contains(key),
        !(old(krnl).ep_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).ep_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).ep_mp.perms_wf(),
        old(krnl).ep_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).ep_mp.spec_index(key).inv(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).ep_mp.spec_index(key).locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).ep_mp.lock_id_by_key(key), KernelObjId::Endpoint(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.ep_mp.wunlock(key, Tracked(&mut *lctx), lp, Ghost(KernelObjId::Endpoint(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        endpoint_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, key, *old(lctx), None);
    };
}

/// Executes the raw release using that primitive's existing physical write-permission requirements.
pub fn release_thread_cell_keeps_holdings(
    krnl: &mut KernelK, key: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).thrd_mp.dom().contains(key),
        !(old(krnl).thrd_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).thrd_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).thrd_mp.spec_index(key).inv(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).thrd_mp.spec_index(key).locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).thrd_mp.lock_id_by_key(key), KernelObjId::Thread(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.thrd_mp.wunlock(key, Tracked(&mut *lctx), lp, Ghost(KernelObjId::Thread(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        thread_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, key, *old(lctx), None);
    };
}

/// Executes the raw release using that primitive's existing physical write-permission requirements.
pub fn release_pcid_allocator_cell_keeps_holdings(
    krnl: &mut KernelK, key: RwLockPcidAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).pcid_allc_mp.dom().contains(key),
        !(old(krnl).pcid_allc_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).pcid_allc_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).pcid_allc_mp.perms_wf(),
        old(krnl).pcid_allc_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).pcid_allc_mp.spec_index(key).inv(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).pcid_allc_mp.spec_index(key).locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).pcid_allc_mp.lock_id_by_key(key), KernelObjId::PcidAllocator(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.pcid_allc_mp.wunlock(key, Tracked(&mut *lctx), lp, Ghost(KernelObjId::PcidAllocator(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        pcid_allocator_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, key, *old(lctx), None);
    };
}

/// Executes the raw release using that primitive's existing physical write-permission requirements.
pub fn release_page_cell_keeps_holdings(
    krnl: &mut KernelK, index: PageIndex, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).pg_arr.inv(),
        0 <= index < NUM_PAGES,
        old(krnl).pg_arr.spec_index(index).view().wlocked_by(old(lctx)),
        old(krnl).pg_arr.spec_index(index).view().inv(),
        old(krnl).pg_arr.spec_index(index).view().being_killed() == false,
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).pg_arr.spec_index(index).view().locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).pg_arr.lock_id_by_index(index), KernelObjId::Page(index)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.pg_arr.wunlock(index, Tracked(&mut *lctx), lp, Ghost(KernelObjId::Page(index)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        page_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, index, *old(lctx), None);
    };
}

/// Executes the raw release using that primitive's existing physical write-permission requirements.
pub fn release_cpu_cell_keeps_holdings(
    krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().process_source() is Dynamic),
        old(krnl).cpu_arr.spec_index(index).view().wlocked_by(old(lctx)),
        old(krnl).cpu_arr.spec_index(index).view().inv(),
        old(krnl).cpu_arr.spec_index(index).view().being_killed() == false,
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).cpu_arr.lock_id_by_index(index), KernelObjId::Cpu(index)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_arr.wunlock(index, Tracked(&mut *lctx), lp, Ghost(KernelObjId::Cpu(index)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        cpu_write_lock_result_implies_holdings_kept(*old(krnl), *krnl, index, *old(lctx), None);
    };
}

/// Clears the actor's CPU ghost owner before releasing the same lock.
pub fn release_cpu_cell_and_clear_ghost_keeps_holdings(
    krnl: &mut KernelK, index: CpuId, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).cpu_arr.inv(),
        0 <= index < NUM_CPUS,
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_arr.spec_index(index).view().view_rodata().process_source() is Dynamic),
        old(krnl).cpu_arr.spec_index(index).view().wlocked_by(old(lctx)),
        old(krnl).cpu_arr.spec_index(index).view().inv(),
        old(krnl).cpu_arr.spec_index(index).view().being_killed() == false,
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).cpu_arr.lock_id_by_index(index), KernelObjId::Cpu(index)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_arr.set_ghost(index, Ghost(None), Tracked(&*lctx), Tracked(lp.borrow()));
    krnl.cpu_arr.wunlock(index, Tracked(&mut *lctx), lp, Ghost(KernelObjId::Cpu(index)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Executes the raw release using that primitive's existing physical write-permission requirements.
pub fn release_needflush_cell_keeps_holdings(
    krnl: &mut KernelK, row: CpuId, col: Pcid, Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).pcid_needflush.inv(),
        index_valid(NUM_CPUS, row),
        index_valid(PCID_MAX, col),
        old(krnl).pcid_needflush.spec_index(row, col).wlocked_by(old(lctx)),
        old(krnl).pcid_needflush.spec_index(row, col).inv(),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).pcid_needflush.spec_index(row, col).locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).pcid_needflush.lock_id_by_index(row, col), KernelObjId::PcidNeedFlush(row, col)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.pcid_needflush.set_ghost(row, col, Ghost(None), Tracked(&*lctx), Tracked(lp.borrow()));
    krnl.pcid_needflush.wunlock(row, col, Tracked(&mut *lctx), lp, Ghost(KernelObjId::PcidNeedFlush(row, col)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Runs the actual typed thread borrow and pager-descriptor write at its existing kernel entry.
pub fn thread_pager_borrow_writeback_keeps_holdings(krnl: &mut KernelK, thrd_ptr: RwLockThreadPtr, pager_endpoint_index: Option<EndpointIdx>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        lock_perm.view().lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        typed_lock_maps_aligned(old(krnl), lctx),
        pager_endpoint_index matches Some(i) ==> edp_idx_valid(i),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    assert(krnl.thrd_mp.perms_wf() && krnl.thrd_mp.spec_index(thrd_ptr).is_init()) by {
        thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp);
        thread_perms_wf_at(krnl.thrd_mp, thrd_ptr);
    };
    let thread = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
    thread.pager_endpoint_index = pager_endpoint_index;
    assert(other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), lctx.thread_id());
        reveal(other_threads_holdings_kept);
    };
}


/// Executable conditional obstruction across the raw ghost API, which requires a cell token and array
/// invariant. The missing remote owner is a structural premise, with no reachability claim.
pub fn cpu_set_ghost_cannot_repair_missing_thread_owner(
    krnl: &mut KernelK, index: CpuId, key: Ghost<RwLockThreadPtr>,
    Tracked(lctx): Tracked<&LocalContext>, lp: Tracked<&LockPerm>, observer: Ghost<LockThreadId>,
)
    requires
        old(krnl).cpu_arr.inv(),
        index_valid(NUM_CPUS, index),
        old(krnl).cpu_arr.spec_index(index).view().wlocked_by(lctx),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == lctx.thread_id(),
        lp.view().lock_id() == old(krnl).cpu_arr.spec_index(index).view().locking_thread()->Write_lock_id,
        observer.view() != lctx.thread_id(),
        old(krnl).thrd_mp.dom().contains(key.view()),
        old(krnl).thrd_mp.spec_index(key.view()).wlocked_by_thread(observer.view()),
        !old(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(key.view()).view().owning_container),
    ensures
        !other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    krnl.cpu_arr.set_ghost(index, Ghost(Some(lctx.cpu_id())), Tracked(lctx), lp);
    assert(!other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
        missing_observer_thread_owner_implies_holdings_not_kept(*old(krnl), *krnl, key.view(), observer.view(), lctx.thread_id());
    };
}


/// Runs the shared-reader primitive used by the kernel's cpu_set locker.
pub fn acquire_cpu_set_read_cell_keeps_holdings(
    krnl: &mut KernelK, cpu_id: CpuId, key: RwLockCpuSetPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).cpu_set_mp.dom().contains(key),
        cpu_id == old(lctx).cpu_id(),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).cpu_set_mp.perms_wf(),
        !old(krnl).cpu_set_mp.spec_index(key).being_killed(),
        wlock_requires(old(krnl).cpu_set_mp.spec_index(key), old(lctx)),
        old(lctx).lock_id_acyclic(LockId { container: old(krnl).cpu_set_mp.spec_index(key).container_depth(), process: old(krnl).cpu_set_mp.spec_index(key).process_depth(), major: old(krnl).cpu_set_mp.spec_index(key).view().current_lock_major(), minor: seq![key] }),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_set_mp.rlock(cpu_id, key, Tracked(&mut *lctx), Ghost(KernelObjId::CpuSet(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// Runs the shared-reader primitive used by the kernel's cpu_set locker.
pub fn release_cpu_set_read_cell_keeps_holdings(
    krnl: &mut KernelK, cpu_id: CpuId, key: RwLockCpuSetPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).cpu_set_mp.dom().contains(key),
        cpu_id == old(lctx).cpu_id(),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.spec_index(key).rlocked_by(old(lctx)),
        old(krnl).cpu_set_mp.spec_index(key).inv(),
        lock_perm.view().state() is ReadLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_set_mp.spec_index(key).read_lock_perm_match(&lock_perm.view()),
        old(lctx).lock_entry_contains(old(krnl).cpu_set_mp.lock_id_by_key(key), KernelObjId::CpuSet(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_set_mp.runlock(cpu_id, key, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::CpuSet(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

/// Runs the shared-reader primitive used by the kernel's pagetable locker.
pub fn acquire_pagetable_read_cell_keeps_holdings(
    krnl: &mut KernelK, cpu_id: CpuId, key: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(key),
        cpu_id == old(lctx).cpu_id(),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).pt_mp.perms_wf(),
        wlock_requires(old(krnl).pt_mp.spec_index(key), old(lctx)),
        old(lctx).lock_id_acyclic(LockId { container: old(krnl).pt_mp.spec_index(key).container_depth(), process: old(krnl).pt_mp.spec_index(key).process_depth(), major: old(krnl).pt_mp.spec_index(key).view().current_lock_major(), minor: seq![key] }),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.pt_mp.rlock(cpu_id, key, Tracked(&mut *lctx), Ghost(KernelObjId::PageTable(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

/// Runs the shared-reader primitive used by the kernel's pagetable locker.
pub fn release_pagetable_read_cell_keeps_holdings(
    krnl: &mut KernelK, cpu_id: CpuId, key: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(key),
        cpu_id == old(lctx).cpu_id(),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.spec_index(key).rlocked_by(old(lctx)),
        old(krnl).pt_mp.spec_index(key).inv(),
        lock_perm.view().state() is ReadLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(key).read_lock_perm_match(&lock_perm.view()),
        old(lctx).lock_entry_contains(old(krnl).pt_mp.lock_id_by_key(key), KernelObjId::PageTable(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.pt_mp.runlock(cpu_id, key, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::PageTable(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

}
