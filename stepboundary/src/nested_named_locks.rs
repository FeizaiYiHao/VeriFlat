//! Calls the underlying scoped lock operations directly at an invariant kernel entry.
//! Each instantiation uses a concrete KernelK field and the raw primitive's own permission preconditions.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn thrd_mp_mark_kill_keeps_holdings(
    krnl: &mut KernelK, key: RwLockThreadPtr, killer_info: Ghost<KillerInfo>, Tracked(lctx): Tracked<&LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).thrd_mp.dom().contains(key),
        !(old(krnl).thrd_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).thrd_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.spec_index(key).wlocked_by(lctx),
        !old(krnl).thrd_mp.spec_index(key).being_killed(),
        lctx.kernel_view_locking_state() is Release,
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), lctx.thread_id()),
{
    krnl.thrd_mp.mark_kill(key, Tracked(lctx), killer_info);
    assert(other_threads_holdings_kept(*old(krnl), *krnl, lctx.thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), lctx.thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn prc_mp_wlock_unless_killed_keeps_holdings(
    krnl: &mut KernelK, key: RwLockProcessPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).prc_mp.dom().contains(key),
        !(old(krnl).prc_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).prc_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).prc_mp.perms_wf(),
        wlock_requires(old(krnl).prc_mp.spec_index(key), old(lctx)),
        !old(krnl).prc_mp.spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).prc_mp.lock_id_by_key(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.prc_mp.wlock_unless_killed(key, Tracked(&mut *lctx), Ghost(KernelObjId::Process(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn it_mp_wlock_keeps_holdings(
    krnl: &mut KernelK, key: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).it_mp.dom().contains(key),
        old(krnl).it_mp.perms_wf(),
        wlock_requires(old(krnl).it_mp.spec_index(key), old(lctx)),
        old(lctx).lock_id_acyclic(LockId { container: old(krnl).it_mp.spec_index(key).container_depth(), process: old(krnl).it_mp.spec_index(key).process_depth(), major: old(krnl).it_mp.spec_index(key).view().current_lock_major(), minor: seq![key] }),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.it_mp.wlock(key, Tracked(&mut *lctx), Ghost(KernelObjId::IommuTable(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
    ret
}

pub fn it_mp_wunlock_keeps_holdings(
    krnl: &mut KernelK, key: RwLockPageTableRoot, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).it_mp.dom().contains(key),
        !(old(krnl).it_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).it_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).it_mp.perms_wf(),
        old(krnl).it_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).it_mp.spec_index(key).inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).it_mp.spec_index(key).locking_thread() -> Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).it_mp.lock_id_by_key(key), KernelObjId::IommuTable(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.it_mp.wunlock(key, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::IommuTable(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
        reveal(iommu_table_tlb_entries_present);
    };
}

pub fn irt_wlock_keeps_holdings(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).irt.inv(),
        wlock_requires(old(krnl).irt.lock(), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).irt.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.irt.wlock(Tracked(&mut *lctx), Ghost(krnl.irt.lock_id()), Ghost(KernelObjId::IommuRootTable(krnl.irt.view().table_base())));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn irt_wunlock_keeps_holdings(
    krnl: &mut KernelK, lp: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).irt.inv(),
        old(krnl).irt.wlocked_by(old(lctx)),
        lp.view().state() is WriteLock,
        lp.view().thread_id() == old(lctx).thread_id(),
        lp.view().lock_id() == old(krnl).irt.locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(LockId { container: old(krnl).irt.view().container_depth(), process: old(krnl).irt.view().process_depth(), major: old(krnl).irt.view().current_lock_major(), minor: old(krnl).irt.view().lock_minor() }, KernelObjId::IommuRootTable(old(krnl).irt.view().table_base())),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.irt.wunlock(Tracked(&mut *lctx), lp, Ghost(KernelObjId::IommuRootTable(krnl.irt.view().table_base())));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn ctn_mp_dynamic_wlock_keeps_holdings(
    krnl: &mut KernelK, key: RwLockContainerPtr, lock_id: Ghost<LockId>, requested: LockOwnerId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: DynamicWLockResult)
    requires
        old(krnl).inv(),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.spec_index(key).view_rodata().process_source() is Dynamic,
        !(old(krnl).ctn_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        wlock_requires(old(krnl).ctn_mp.spec_index(key), old(lctx)),
        !old(krnl).ctn_mp.spec_index(key).being_killed() ==> {
            &&& lock_id.view() == (LockId { container: old(krnl).ctn_mp.spec_index(key).container_depth(), process: requested, major: old(krnl).ctn_mp.spec_index(key).view().current_lock_major(), minor: seq![key] })
            &&& old(lctx).lock_id_acyclic(lock_id.view())
        },
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.ctn_mp.dynamic_wlock(key, Tracked(&mut *lctx), lock_id, Ghost(KernelObjId::Container(key)), requested);
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn ctn_mp_dynamic_wunlock_keeps_holdings(
    krnl: &mut KernelK, key: RwLockContainerPtr, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.spec_index(key).view_rodata().process_source() is Dynamic,
        !old(krnl).ctn_mp.spec_index(key).being_killed(),
        old(krnl).ctn_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).ctn_mp.spec_index(key).inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).ctn_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).ctn_mp.lock_id_by_key(key), KernelObjId::Container(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.ctn_mp.dynamic_wunlock(key, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::Container(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn ctn_mp_try_wlock_dynamic_and_mark_kill_keeps_holdings(
    krnl: &mut KernelK, key: RwLockContainerPtr, lock_id: Ghost<LockId>, killer_info: Ghost<KillerInfo>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).ctn_mp.dom().contains(key),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.spec_index(key).view_rodata().process_source() is Dynamic,
        wlock_requires(old(krnl).ctn_mp.spec_index(key), old(lctx)),
        !old(krnl).ctn_mp.spec_index(key).being_killed() ==> {
            &&& lock_id.view() == (LockId { container: old(krnl).ctn_mp.spec_index(key).container_depth(), process: LockOwnerId::High, major: old(krnl).ctn_mp.spec_index(key).view().current_lock_major(), minor: seq![key] })
            &&& old(lctx).lock_id_acyclic(lock_id.view())
        },
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.ctn_mp.try_wlock_dynamic_and_mark_kill(key, Tracked(&mut *lctx), lock_id, Ghost(KernelObjId::Container(key)), Ghost(LockOwnerId::High), killer_info);
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn prc_mp_try_wlock_and_mark_kill_keeps_holdings(
    krnl: &mut KernelK, key: RwLockProcessPtr, killer_info: Ghost<KillerInfo>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).prc_mp.dom().contains(key),
        !(old(krnl).prc_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).prc_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).prc_mp.perms_wf(),
        wlock_requires(old(krnl).prc_mp.spec_index(key), old(lctx)),
        !old(krnl).prc_mp.spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).prc_mp.lock_id_by_key(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.prc_mp.try_wlock_and_mark_kill(key, Tracked(&mut *lctx), Ghost(KernelObjId::Process(key)), killer_info);
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_set_mp_try_wlock_and_mark_kill_keeps_holdings(
    krnl: &mut KernelK, key: RwLockCpuSetPtr, killer_info: Ghost<KillerInfo>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).cpu_set_mp.dom().contains(key),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).cpu_set_mp.perms_wf(),
        wlock_requires(old(krnl).cpu_set_mp.spec_index(key), old(lctx)),
        !old(krnl).cpu_set_mp.spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(krnl).cpu_set_mp.lock_id_by_key(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_set_mp.try_wlock_and_mark_kill(key, Tracked(&mut *lctx), Ghost(KernelObjId::CpuSet(key)), killer_info);
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_set_mp_rlock_unless_killed_keeps_holdings(
    krnl: &mut KernelK, key: RwLockCpuSetPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Option<Tracked<LockPerm>>)
    requires
        old(krnl).inv(),
        old(krnl).cpu_set_mp.dom().contains(key),
        cpu_id == old(lctx).cpu_id(),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).cpu_set_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).cpu_set_mp.perms_wf(),
        wlock_requires(old(krnl).cpu_set_mp.spec_index(key), old(lctx)),
        !old(krnl).cpu_set_mp.spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(LockId {
            container: old(krnl).cpu_set_mp.spec_index(key).container_depth(), process: old(krnl).cpu_set_mp.spec_index(key).process_depth(), major: old(krnl).cpu_set_mp.spec_index(key).view().current_lock_major(), minor: seq![key] }),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_set_mp.rlock_unless_killed(cpu_id, key, Tracked(&mut *lctx), Ghost(KernelObjId::CpuSet(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn pt_mp_downgrade_keeps_holdings(
    krnl: &mut KernelK, key: RwLockPageTableRoot, cpu_id: CpuId, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(key),
        cpu_id == old(lctx).cpu_id(),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).pt_mp.spec_index(key).inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).pt_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).pt_mp.lock_id_by_key(key), KernelObjId::PageTable(key)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.pt_mp.downgrade(cpu_id, key, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::PageTable(key)));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_offline_mp_wlock_flag_keeps_holdings(
    krnl: &mut KernelK, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).cpu_offline_mp.perms_wf(),
        old(krnl).cpu_offline_mp.dom().contains(flags_ptr),
        old(krnl).cpu_offline_mp.spec_index(flags_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        wlock_requires(old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view(), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.cpu_offline_mp.wlock_flag(flags_ptr, cpu_id, Tracked(&mut *lctx));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn cpu_offline_mp_wunlock_flag_keeps_holdings(
    krnl: &mut KernelK, flags_ptr: RwLockCpuOfflineFlagsPtr, cpu_id: CpuId, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).cpu_offline_mp.perms_wf(),
        old(krnl).cpu_offline_mp.dom().contains(flags_ptr),
        old(krnl).cpu_offline_mp.spec_index(flags_ptr).inv(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().wlocked_by(old(lctx)),
        old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().being_killed() == false,
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).cpu_offline_mp.spec_index(flags_ptr).flags.lock_id_by_index(cpu_id), KernelObjId::CpuOfflineFlag(flags_ptr, cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.cpu_offline_mp.wunlock_flag(flags_ptr, cpu_id, Tracked(&mut *lctx), lock_perm);
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_4k_mp_wlock_quota_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        wlock_requires(old(krnl).allc_4k_mp.spec_index(alloc_ptr).quota, old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_4k_mp.spec_index(alloc_ptr).quota.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_4k_mp.wlock_quota(alloc_ptr, Tracked(&mut *lctx), Ghost(PageSize::SZ4k));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_4k_mp_wunlock_quota_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).quota.wlocked_by(old(lctx)),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).quota.inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr).quota.locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_4k_mp.spec_index(alloc_ptr).quota.lock_id(), KernelObjId::AllocatorQuota(PageSize::SZ4k, alloc_ptr)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_4k_mp.wunlock_quota(alloc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ4k));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_4k_mp_wlock_cache_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        wlock_requires(old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view(), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.lock_id_by_index(cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_4k_mp.wlock_cache(alloc_ptr, cpu_id, Tracked(&mut *lctx), Ghost(PageSize::SZ4k));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_4k_mp_wunlock_cache_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().wlocked_by(old(lctx)),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().being_killed() == false,
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_4k_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).lock_id(), KernelObjId::AllocatorCache(PageSize::SZ4k, alloc_ptr, cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_4k_mp.wunlock_cache(alloc_ptr, cpu_id, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ4k));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_4k_mp_wlock_global_pool_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        wlock_requires(old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool, old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_4k_mp.wlock_global_pool(alloc_ptr, Tracked(&mut *lctx), Ghost(PageSize::SZ4k));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_4k_mp_wunlock_global_pool_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_4k_mp.perms_wf(),
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.wlocked_by(old(lctx)),
        old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_4k_mp.spec_index(alloc_ptr).global_pool.lock_id(), KernelObjId::AllocatorGlobalPool(PageSize::SZ4k, alloc_ptr)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_4k_mp.wunlock_global_pool(alloc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ4k));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_2m_mp_wlock_quota_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        wlock_requires(old(krnl).allc_2m_mp.spec_index(alloc_ptr).quota, old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_2m_mp.spec_index(alloc_ptr).quota.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_2m_mp.wlock_quota(alloc_ptr, Tracked(&mut *lctx), Ghost(PageSize::SZ2m));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_2m_mp_wunlock_quota_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).quota.wlocked_by(old(lctx)),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).quota.inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr).quota.locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_2m_mp.spec_index(alloc_ptr).quota.lock_id(), KernelObjId::AllocatorQuota(PageSize::SZ2m, alloc_ptr)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_2m_mp.wunlock_quota(alloc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ2m));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_2m_mp_wlock_cache_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        wlock_requires(old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view(), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.lock_id_by_index(cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_2m_mp.wlock_cache(alloc_ptr, cpu_id, Tracked(&mut *lctx), Ghost(PageSize::SZ2m));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_2m_mp_wunlock_cache_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().wlocked_by(old(lctx)),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().being_killed() == false,
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_2m_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).lock_id(), KernelObjId::AllocatorCache(PageSize::SZ2m, alloc_ptr, cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_2m_mp.wunlock_cache(alloc_ptr, cpu_id, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ2m));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_2m_mp_wlock_global_pool_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        wlock_requires(old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool, old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_2m_mp.wlock_global_pool(alloc_ptr, Tracked(&mut *lctx), Ghost(PageSize::SZ2m));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_2m_mp_wunlock_global_pool_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_2m_mp.perms_wf(),
        old(krnl).allc_2m_mp.dom().contains(alloc_ptr),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.wlocked_by(old(lctx)),
        old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_2m_mp.spec_index(alloc_ptr).global_pool.lock_id(), KernelObjId::AllocatorGlobalPool(PageSize::SZ2m, alloc_ptr)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_2m_mp.wunlock_global_pool(alloc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ2m));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_1g_mp_wlock_quota_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        wlock_requires(old(krnl).allc_1g_mp.spec_index(alloc_ptr).quota, old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_1g_mp.spec_index(alloc_ptr).quota.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_1g_mp.wlock_quota(alloc_ptr, Tracked(&mut *lctx), Ghost(PageSize::SZ1g));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_1g_mp_wunlock_quota_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).quota.wlocked_by(old(lctx)),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).quota.inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_1g_mp.spec_index(alloc_ptr).quota.locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_1g_mp.spec_index(alloc_ptr).quota.lock_id(), KernelObjId::AllocatorQuota(PageSize::SZ1g, alloc_ptr)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_1g_mp.wunlock_quota(alloc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ1g));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_1g_mp_wlock_cache_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        wlock_requires(old(krnl).allc_1g_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view(), old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_1g_mp.spec_index(alloc_ptr).cpu_caches.lock_id_by_index(cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_1g_mp.wlock_cache(alloc_ptr, cpu_id, Tracked(&mut *lctx), Ghost(PageSize::SZ1g));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_1g_mp_wunlock_cache_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, cpu_id: CpuId, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        index_valid(NUM_CPUS, cpu_id),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().wlocked_by(old(lctx)),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().being_killed() == false,
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_1g_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_1g_mp.spec_index(alloc_ptr).cpu_caches.spec_index(cpu_id).lock_id(), KernelObjId::AllocatorCache(PageSize::SZ1g, alloc_ptr, cpu_id)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_1g_mp.wunlock_cache(alloc_ptr, cpu_id, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ1g));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}

pub fn allc_1g_mp_wlock_global_pool_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(krnl).inv(),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        wlock_requires(old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool, old(lctx)),
        old(lctx).lock_id_acyclic(old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.lock_id()),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.allc_1g_mp.wlock_global_pool(alloc_ptr, Tracked(&mut *lctx), Ghost(PageSize::SZ1g));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
    ret
}

pub fn allc_1g_mp_wunlock_global_pool_keeps_holdings(
    krnl: &mut KernelK, alloc_ptr: RwLockPageAllocatorPtr, lock_perm: Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
)
    requires
        old(krnl).inv(),
        old(krnl).allc_1g_mp.perms_wf(),
        old(krnl).allc_1g_mp.dom().contains(alloc_ptr),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).wf(),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.wlocked_by(old(lctx)),
        old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).allc_1g_mp.spec_index(alloc_ptr).global_pool.lock_id(), KernelObjId::AllocatorGlobalPool(PageSize::SZ1g, alloc_ptr)),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
{
    krnl.allc_1g_mp.wunlock_global_pool(alloc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ1g));
    assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by {
        kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(krnl), old(lctx).thread_id());
        reveal(other_threads_holdings_kept);
    };
}


/// The tracked take used at thread exit and context switch changes only the actor's frame slot.
/// A thread-exit section can already have taken other permissions when this operation runs.
pub proof fn actor_trap_frame_take_carries_holdings(
    section_start: KernelK, tracked krnl: &mut KernelK, tracked lctx: &LocalContext,
) -> (tracked frame: TrapFramePerm)
    requires
        old(krnl).cpu_trap_frame.view().view().dom().contains(lctx.cpu_id()),
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    let tracked frame = krnl.cpu_trap_frame.borrow_mut().take(lctx);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
    frame
}

}
