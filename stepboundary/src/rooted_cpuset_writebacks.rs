//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;
use vstd::simple_pptr::PointsTo;

verus! {

pub fn cpu_set_owned_cpus_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr, v: CpuId, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.dom().contains(key),
        old(krnl).cpu_set_mp.typed_lock_map_aligned(lctx.cpu_set_lock_map(), lctx.thread_id()),
        old(krnl).cpu_set_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).cpu_set_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.wf(),
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.view().contains(v) == false,
        0 <= v < NUM_CPUS,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.cpu_set_mp.borrow_mut_typed(key, Ghost(lctx.cpu_set_lock_map()), Tracked(lctx), lock_perm);
    value.owned_cpus.insert(v);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_set_owned_cpus_insert_closed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr, v: CpuId, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.dom().contains(key),
        old(krnl).cpu_set_mp.typed_lock_map_aligned(lctx.cpu_set_lock_map(), lctx.thread_id()),
        old(krnl).cpu_set_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).cpu_set_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.wf(),
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.view().contains(v) == false,
        0 <= v < NUM_CPUS,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.cpu_set_mp.borrow_mut_typed(key, Ghost(lctx.cpu_set_lock_map()), Tracked(lctx), lock_perm);
    value.owned_cpus.insert_closed(v);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_set_owned_cpus_remove_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr, v: CpuId, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.dom().contains(key),
        old(krnl).cpu_set_mp.typed_lock_map_aligned(lctx.cpu_set_lock_map(), lctx.thread_id()),
        old(krnl).cpu_set_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).cpu_set_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.wf(),
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.view().contains(v) == true,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.cpu_set_mp.borrow_mut_typed(key, Ghost(lctx.cpu_set_lock_map()), Tracked(lctx), lock_perm);
    value.owned_cpus.remove(v);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_set_owned_cpus_mark_closed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr, v: CpuId, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.dom().contains(key),
        old(krnl).cpu_set_mp.typed_lock_map_aligned(lctx.cpu_set_lock_map(), lctx.thread_id()),
        old(krnl).cpu_set_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).cpu_set_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.wf(),
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.view().contains(v),
        !old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.closed_view().contains(v),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.cpu_set_mp.borrow_mut_typed(key, Ghost(lctx.cpu_set_lock_map()), Tracked(lctx), lock_perm);
    value.owned_cpus.mark_closed(v);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_set_owned_cpus_mark_open_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr, v: CpuId, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.dom().contains(key),
        old(krnl).cpu_set_mp.typed_lock_map_aligned(lctx.cpu_set_lock_map(), lctx.thread_id()),
        old(krnl).cpu_set_mp.spec_index(key).is_init(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == lctx.thread_id(),
        typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), key, TypedLockMode::Write),
        lock_perm.view().lock_id() == old(krnl).cpu_set_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.wf(),
        old(krnl).cpu_set_mp.spec_index(key).view().owned_cpus.closed_view().contains(v),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let value = krnl.cpu_set_mp.borrow_mut_typed(key, Ghost(lctx.cpu_set_lock_map()), Tracked(lctx), lock_perm);
    value.owned_cpus.mark_open(v);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn cpu_set_wlock_unless_killed_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_set_mp.dom().contains(key),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).cpu_set_mp.perms_wf(),
        wlock_requires(old(krnl).cpu_set_mp.spec_index(key), old(lctx)),
        !old(krnl).cpu_set_mp.spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).cpu_set_mp.lock_id_by_key(key)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_set_mp.wlock_unless_killed(key, Tracked(lctx), Ghost(KernelObjId::CpuSet(key)));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_set_wunlock_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockCpuSetPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).cpu_set_mp.dom().contains(key),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).cpu_set_mp.perms_wf(),
        old(krnl).cpu_set_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).cpu_set_mp.spec_index(key).inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).cpu_set_mp.spec_index(key).locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).cpu_set_mp.lock_id_by_key(key), KernelObjId::CpuSet(key)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_set_mp.wunlock(key, Tracked(lctx), lock_perm, Ghost(KernelObjId::CpuSet(key)));
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
