// Module group: `syscall_new_process_with_iommu_release`, `syscall_new_process_with_iommu_publish`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_new_process_spec::{new_process_publish_step, new_process_publish_step_pre};
#[cfg(verus_keep_ghost)]
use super::syscall_new_process_trace::new_process_publish_step_pre_from_k;
use super::syscall_new_process_publish_step::end_new_process_publish_step;

// ---- syscall_new_process_with_iommu_release.rs ----
verus! {
pub(super) fn release_staged_process_with_iommu_input_locks(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockProcessPtr,
    child_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr,
    source_pagetable_ptr: RwLockPageTableRoot, target_pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot,
    process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr,
    Tracked(process_page_lock_perm): Tracked<LockPerm>, Tracked(pagetable_page_lock_perm): Tracked<LockPerm>,
    Tracked(l4_page_lock_perm): Tracked<LockPerm>, Tracked(iommu_table_page_lock_perm): Tracked<LockPerm>,
    Tracked(iommu_l4_page_lock_perm): Tracked<LockPerm>, Tracked(parent_lock_perm): Tracked<LockPerm>,
)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Release,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        page_ptr_valid(iommu_table_pg_ptr),
        page_ptr_valid(iommu_l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        process_pg_ptr != iommu_table_pg_ptr,
        process_pg_ptr != iommu_l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != iommu_table_pg_ptr,
        pagetable_pg_ptr != iommu_l4_pg_ptr,
        l4_pg_ptr != iommu_table_pg_ptr,
        l4_pg_ptr != iommu_l4_pg_ptr,
        iommu_table_pg_ptr != iommu_l4_pg_ptr,
        old(lctx).page_lock_map().dom() =~= set![page_ptr2page_index(process_pg_ptr), page_ptr2page_index(pagetable_pg_ptr), page_ptr2page_index(l4_pg_ptr), page_ptr2page_index(iommu_table_pg_ptr), page_ptr2page_index(iommu_l4_pg_ptr)],
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(process_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(pagetable_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(l4_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(iommu_table_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(iommu_l4_pg_ptr), TypedLockMode::Write),
        process_page_lock_perm.state() is WriteLock,
        process_page_lock_perm.thread_id() == old(lctx).thread_id(),
        process_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().locking_thread()->Write_lock_id,
        pagetable_page_lock_perm.state() is WriteLock,
        pagetable_page_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().locking_thread()->Write_lock_id,
        l4_page_lock_perm.state() is WriteLock,
        l4_page_lock_perm.thread_id() == old(lctx).thread_id(),
        l4_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().locking_thread()->Write_lock_id,
        iommu_table_page_lock_perm.state() is WriteLock,
        iommu_table_page_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_table_pg_ptr)).view().locking_thread()->Write_lock_id,
        iommu_l4_page_lock_perm.state() is WriteLock,
        iommu_l4_page_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_l4_page_lock_perm.token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_l4_pg_ptr)).view().locking_thread()->Write_lock_id,
        old(krnl).prc_mp.dom().contains(parent_ptr),
        old(krnl).prc_mp.dom().contains(child_ptr),
        parent_ptr != child_ptr,
        old(krnl).prc_mp.spec_index(child_ptr).view().it_ptr == Some(iommu_table_ptr),
        old(krnl).prc_mp.spec_index(parent_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_ptr).view().state.view() is Zombie,
        !old(krnl).prc_mp.spec_index(parent_ptr).being_killed(),
        !old(krnl).prc_mp.spec_index(child_ptr).being_killed(),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_ptr, TypedLockMode::Write),
        parent_lock_perm.state() is WriteLock,
        parent_lock_perm.thread_id() == old(lctx).thread_id(),
        parent_lock_perm.token() == old(krnl).prc_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom() =~= set![parent_ptr, child_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, target_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom() =~= set![iommu_table_ptr],
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
    ensures
        final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, parent_ptr),
        final(krnl).prc_mp.spec_index(parent_ptr).view_rodata() == old(krnl).prc_mp.spec_index(parent_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(parent_ptr).view_ghost() == old(krnl).prc_mp.spec_index(parent_ptr).view_ghost(),
        final(krnl).prc_mp.spec_index(parent_ptr).being_killed() == old(krnl).prc_mp.spec_index(parent_ptr).being_killed(),
        final(krnl).prc_mp.spec_index(parent_ptr).locking_thread() is None,
        final(krnl).inv(),
        final(lctx).lock_phase() is Release,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map() == old(lctx).page_lock_map().remove(page_ptr2page_index(iommu_l4_pg_ptr)).remove(page_ptr2page_index(iommu_table_pg_ptr))
            .remove(page_ptr2page_index(l4_pg_ptr)).remove(page_ptr2page_index(pagetable_pg_ptr)).remove(page_ptr2page_index(process_pg_ptr)),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map().remove(parent_ptr),
        final(lctx).process_lock_map().dom() =~= set![child_ptr],
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map() == old(lctx).pcid_counter_lock_map(),
        final(lctx).pcid_allocator_lock_map() == old(lctx).pcid_allocator_lock_map(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        *final(krnl) == (KernelK { pg_arr: final(krnl).pg_arr, prc_mp: final(krnl).prc_mp, ..*old(krnl) }),
        final(krnl).prc_mp.spec_index(parent_ptr).view() == old(krnl).prc_mp.spec_index(parent_ptr).view(),
{
    proof { assert(old(krnl).prc_mp.spec_index(parent_ptr).view().it_ptr != Some(iommu_table_ptr)) by { process_iommu_table_wf_process_at(old(krnl).prc_mp, old(krnl).it_mp, parent_ptr); process_iommu_table_wf_process_at(old(krnl).prc_mp, old(krnl).it_mp, child_ptr); }; }
    krnl.wunlock_page(page_ptr2page_index(iommu_l4_pg_ptr), Tracked(&mut *lctx), Tracked(iommu_l4_page_lock_perm));
    krnl.wunlock_page(page_ptr2page_index(iommu_table_pg_ptr), Tracked(&mut *lctx), Tracked(iommu_table_page_lock_perm));
    krnl.wunlock_page(page_ptr2page_index(l4_pg_ptr), Tracked(&mut *lctx), Tracked(l4_page_lock_perm));
    krnl.wunlock_page(page_ptr2page_index(pagetable_pg_ptr), Tracked(&mut *lctx), Tracked(pagetable_page_lock_perm));
    krnl.wunlock_page(page_ptr2page_index(process_pg_ptr), Tracked(&mut *lctx), Tracked(process_page_lock_perm));
    krnl.wunlock_process(parent_ptr, Tracked(&mut *lctx), Tracked(parent_lock_perm));
}
}

// ---- syscall_new_process_with_iommu_publish.rs ----
verus! {
pub(super) fn publish_staged_process_with_iommu(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
    ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockProcessPtr, current_thrd_ptr: RwLockThreadPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr,
    source_pagetable_ptr: RwLockPageTableRoot, source_range: &VaRange4k, pcid: Pcid, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, process_page_lock_perm: Tracked<LockPerm>, pagetable_page_lock_perm: Tracked<LockPerm>,
    l4_page_lock_perm: Tracked<LockPerm>, iommu_table_page_lock_perm: Tracked<LockPerm>, iommu_l4_page_lock_perm: Tracked<LockPerm>,
    Tracked(cpu_lock_perm): Tracked<&LockPerm>, parent_lock_perm: Tracked<LockPerm>, Tracked(current_thread_lock_perm): Tracked<&LockPerm>,
    Tracked(source_pagetable_lock_perm): Tracked<&LockPerm>, Ghost(regs): Ghost<Registers>, Ghost(uses_fp): Ghost<bool>, Ghost(edp_idx): Ghost<Option<EndpointIdx>>,
) -> (ret: (RwLockProcessPtr, RwLockPageTableRoot, RwLockPageTableRoot, Tracked<LockPerm>, Tracked<LockPerm>, Tracked<LockPerm>))
    requires
        old(steps).snapshot_k() == *old(krnl),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> old(krnl).cpu_op.view().view()[old(lctx).cpu_id() as int] is InStep,
        old(lctx).lock_phase() is Acquire,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        old(krnl).pcid_allc_mp.dom().contains(pcid_allc_ptr),
        old(krnl).prc_mp.dom().contains(parent_ptr),
        old(krnl).prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_ptr, TypedLockMode::Write),
        !old(krnl).prc_mp.spec_index(parent_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(parent_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(parent_ptr).view().state.view() is Zombie,
        parent_lock_perm.view().state() is WriteLock,
        parent_lock_perm.view().thread_id() == old(lctx).thread_id(),
        parent_lock_perm.view().token() == old(krnl).prc_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == source_pagetable_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_4k.view() == set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr],
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_2m.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_allc_cache_1g.view().is_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::NewProcess(NewProcessProgress { range: *source_range, regs, uses_fp, edp_idx, with_iommu: true, pcid, child: None })),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() == Some(pcid),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited.view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 5,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).wf(),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        source_pagetable_lock_perm.state() is ReadLock,
        source_pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), source_pagetable_lock_perm.token()),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))] old(lctx).pagetable_window_lock_map().dom().contains((p, w)) ==> p == source_pagetable_ptr,
        page_ptr_valid(process_pg_ptr) && page_ptr_valid(pagetable_pg_ptr) && page_ptr_valid(l4_pg_ptr) && page_ptr_valid(iommu_table_pg_ptr) && page_ptr_valid(iommu_l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr && process_pg_ptr != l4_pg_ptr && process_pg_ptr != iommu_table_pg_ptr && process_pg_ptr != iommu_l4_pg_ptr
            && pagetable_pg_ptr != l4_pg_ptr && pagetable_pg_ptr != iommu_table_pg_ptr && pagetable_pg_ptr != iommu_l4_pg_ptr
            && l4_pg_ptr != iommu_table_pg_ptr && l4_pg_ptr != iommu_l4_pg_ptr && iommu_table_pg_ptr != iommu_l4_pg_ptr,
        !old(krnl).prc_mp.dom().contains(process_pg_ptr),
        !old(krnl).pt_mp.dom().contains(pagetable_pg_ptr),
        !old(krnl).it_mp.dom().contains(iommu_table_pg_ptr),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_table_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: current_thrd_ptr }),
        old(krnl).pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        old(krnl).pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        old(krnl).pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_table_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(process_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(pagetable_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(l4_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(iommu_table_pg_ptr), TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).page_lock_map(), page_ptr2page_index(iommu_l4_pg_ptr), TypedLockMode::Write),
        process_page_lock_perm.view().state() is WriteLock && process_page_lock_perm.view().thread_id() == old(lctx).thread_id()
            && process_page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().locking_thread()->Write_lock_id,
        pagetable_page_lock_perm.view().state() is WriteLock && pagetable_page_lock_perm.view().thread_id() == old(lctx).thread_id()
            && pagetable_page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().locking_thread()->Write_lock_id,
        l4_page_lock_perm.view().state() is WriteLock && l4_page_lock_perm.view().thread_id() == old(lctx).thread_id()
            && l4_page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().locking_thread()->Write_lock_id,
        iommu_table_page_lock_perm.view().state() is WriteLock && iommu_table_page_lock_perm.view().thread_id() == old(lctx).thread_id()
            && iommu_table_page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_table_pg_ptr)).view().locking_thread()->Write_lock_id,
        iommu_l4_page_lock_perm.view().state() is WriteLock && iommu_l4_page_lock_perm.view().thread_id() == old(lctx).thread_id()
            && iommu_l4_page_lock_perm.view().token() == old(krnl).pg_arr.spec_index(page_ptr2page_index(iommu_l4_pg_ptr)).view().locking_thread()->Write_lock_id,
        old(lctx).page_lock_map().dom() == set![page_ptr2page_index(process_pg_ptr), page_ptr2page_index(pagetable_pg_ptr), page_ptr2page_index(l4_pg_ptr), page_ptr2page_index(iommu_table_pg_ptr), page_ptr2page_index(iommu_l4_pg_ptr)],
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom() =~= set![parent_ptr],
        old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view() == old(steps).view().push(final(steps).view().last()),
        new_process_publish_step_pre(final(steps).view().last().old_u, cpu_id),
        new_process_publish_step(final(steps).view().last().old_u, final(steps).view().last().new_u, cpu_id),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).snapshot_k() == *final(krnl),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).page_lock_map().dom().is_empty(),
        final(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        final(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        final(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        final(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        final(lctx).container_lock_map().dom().is_empty(),
        final(lctx).process_lock_map().dom() =~= set![ret.0],
        final(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr],
        final(lctx).scheduler_lock_map().dom().is_empty(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).pagetable_lock_map().dom() =~= set![source_pagetable_ptr, ret.1],
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map().dom() =~= set![ret.2],
        final(lctx).iommu_root_table_lock_map().dom().is_empty(),
        final(lctx).pcid_needflush_lock_map().dom().is_empty(),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        held_endpoints_unchanged(old(krnl).edp_mp, final(krnl).edp_mp, old(lctx)),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.thread_id() == final(lctx).thread_id(),
        cpu_lock_perm.token() == final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        final(krnl).ctn_mp.dom().contains(ctn_ptr),
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr,
        final(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k,
        final(krnl).prc_mp.dom().contains(ret.0),
        typed_lock_map_contains_mode(final(lctx).process_lock_map(), ret.0, TypedLockMode::Write),
        !final(krnl).prc_mp.spec_index(ret.0).being_killed(),
        final(krnl).prc_mp.spec_index(ret.0).view().state.view() is Creating,
        !final(krnl).prc_mp.spec_index(ret.0).view().zombie,
        final(krnl).prc_mp.spec_index(ret.0).view_rodata().view().owning_ctn == ctn_ptr,
        final(krnl).prc_mp.spec_index(ret.0).view_rodata().view().pt_ptr == ret.1,
        final(krnl).prc_mp.spec_index(ret.0).view().it_ptr == Some(ret.2),
        final(krnl).it_mp.dom().contains(ret.2),
        final(krnl).it_mp.spec_index(ret.2).view().is_empty(),
        typed_lock_map_contains_mode(final(lctx).iommu_table_lock_map(), ret.2, TypedLockMode::Write),
        ret.3.view().state() is WriteLock,
        ret.3.view().thread_id() == final(lctx).thread_id(),
        ret.3.view().token() == final(krnl).prc_mp.spec_index(ret.0).locking_thread()->Write_lock_id,
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        typed_lock_map_contains_mode(final(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        !final(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().exited,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc == parent_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_prc != ret.0,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_ctn == ctn_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().prc_pt_ptr == source_pagetable_ptr,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k {
            source_range: *source_range, target_range: *source_range, shared: 0,
            directory: Map4kDirectory::None, origin: Share4kOrigin::NewProcess(NewProcessProgress { range: *source_range, regs, uses_fp, edp_idx, with_iommu: true, pcid, child: Some(ret.0) }),
        }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().free_quota_pending_empty(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k - 5,
        current_thread_lock_perm.thread_id() == final(lctx).thread_id(),
        current_thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        source_pagetable_ptr != ret.1,
        final(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).view().higher.prc_ptr == parent_ptr,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), source_pagetable_ptr).wf(),
        source_pagetable_lock_perm.thread_id() == final(lctx).thread_id(),
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).view() == old(krnl).pt_mp.spec_index(source_pagetable_ptr).view(),
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(final(lctx).thread_id(), source_pagetable_lock_perm.token()),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        final(krnl).pt_mp.dom().contains(ret.1),
        typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), ret.1, TypedLockMode::Write),
        final(krnl).pt_mp.spec_index(ret.1).view().higher.prc_ptr == ret.0,
        final(krnl).pt_mp.spec_index(ret.1).view().higher.kernel_l4_end == old(krnl).pt_mp.spec_index(source_pagetable_ptr).view().higher.kernel_l4_end,
        whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), ret.1).is_empty(),
        final(krnl).pt_mp.spec_index(ret.1).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty(),
        ret.4.view().state() is WriteLock,
        ret.4.view().thread_id() == final(lctx).thread_id(),
        ret.4.view().token() == final(krnl).pt_mp.spec_index(ret.1).locking_thread()->Write_lock_id,
        ret.5.view().state() is WriteLock,
        ret.5.view().thread_id() == final(lctx).thread_id(),
        ret.5.view().token() == final(krnl).it_mp.spec_index(ret.2).locking_thread()->Write_lock_id,
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    let tracked mut parent_lock_perm = parent_lock_perm.get();
    let tracked process_page_lock_perm = process_page_lock_perm.get();
    let tracked pagetable_page_lock_perm = pagetable_page_lock_perm.get();
    let tracked l4_page_lock_perm = l4_page_lock_perm.get();
    let tracked iommu_table_page_lock_perm = iommu_table_page_lock_perm.get();
    let tracked iommu_l4_page_lock_perm = iommu_l4_page_lock_perm.get();
    proof {
        assert(krnl.prc_mp.spec_index(parent_ptr).view_rodata().view().depth < usize::MAX) by {
            let uppers = krnl.prc_mp.spec_index(parent_ptr).view().uppertree_seq.view();
            assert(uppers.no_duplicates() && uppers.len() == krnl.prc_mp.spec_index(parent_ptr).view_rodata().view().depth) by { process_objects_wf_at(krnl.prc_mp, parent_ptr); };
            assert(uppers.len() <= NUM_PAGES) by {
                let c = krnl.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn;
                let tree = krnl.ctn_mp.spec_index(c).view_ghost().owned_prcs.view();
                container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, parent_ptr); container_process_wf_container_at(krnl.ctn_mp, krnl.prc_mp, c, parent_ptr);
                container_process_tree_wf_at(krnl.ctn_mp, krnl.prc_mp, c); process_uppertree_seq_wf_implies_ancestors_in_dom(krnl.ctn_mp.spec_index(c).view().root_prc, tree, krnl.prc_mp, parent_ptr);
                distinct_process_or_thread_ptrs_implies_seq_len_le_num_pages(&*krnl, uppers);
            };
        };
        assert(new_process_publish_step_pre(kernel_k_to_kernel_u(*old(krnl)), cpu_id)) by {
            process_thread_wf_thread_at(old(krnl).prc_mp, old(krnl).thrd_mp, current_thrd_ptr);
            new_process_publish_step_pre_from_k(old(krnl), old(lctx), cpu_id, parent_ptr, current_thrd_ptr, ctn_ptr, *source_range, regs, uses_fp, edp_idx, true, pcid);
        };
        assert(page_ptr2page_index(process_pg_ptr) != page_ptr2page_index(pagetable_pg_ptr) && page_ptr2page_index(process_pg_ptr) != page_ptr2page_index(l4_pg_ptr)
            && page_ptr2page_index(process_pg_ptr) != page_ptr2page_index(iommu_table_pg_ptr) && page_ptr2page_index(process_pg_ptr) != page_ptr2page_index(iommu_l4_pg_ptr)
            && page_ptr2page_index(pagetable_pg_ptr) != page_ptr2page_index(l4_pg_ptr) && page_ptr2page_index(pagetable_pg_ptr) != page_ptr2page_index(iommu_table_pg_ptr)
                && page_ptr2page_index(pagetable_pg_ptr) != page_ptr2page_index(iommu_l4_pg_ptr)
            && page_ptr2page_index(l4_pg_ptr) != page_ptr2page_index(iommu_table_pg_ptr) && page_ptr2page_index(l4_pg_ptr) != page_ptr2page_index(iommu_l4_pg_ptr)
                && page_ptr2page_index(iommu_table_pg_ptr) != page_ptr2page_index(iommu_l4_pg_ptr)) by {
            page_ptr2page_index_neq(process_pg_ptr, pagetable_pg_ptr);
            page_ptr2page_index_neq(process_pg_ptr, l4_pg_ptr);
            page_ptr2page_index_neq(process_pg_ptr, iommu_table_pg_ptr);
            page_ptr2page_index_neq(process_pg_ptr, iommu_l4_pg_ptr);
            page_ptr2page_index_neq(pagetable_pg_ptr, l4_pg_ptr);
            page_ptr2page_index_neq(pagetable_pg_ptr, iommu_table_pg_ptr);
            page_ptr2page_index_neq(pagetable_pg_ptr, iommu_l4_pg_ptr);
            page_ptr2page_index_neq(l4_pg_ptr, iommu_table_pg_ptr);
            page_ptr2page_index_neq(l4_pg_ptr, iommu_l4_pg_ptr);
            page_ptr2page_index_neq(iommu_table_pg_ptr, iommu_l4_pg_ptr);
        };
    }
    proof { thread_cpu_wf_thread_at(krnl.thrd_mp, krnl.cpu_arr, current_thrd_ptr); }
    let (child_ptr, target_pagetable_ptr, iommu_table_ptr, Tracked(child_lock_perm), Tracked(target_pagetable_lock_perm), Tracked(iommu_table_lock_perm)) = create_process_with_iommu_from_staged_pages(
        krnl, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, current_thrd_ptr,
        ctn_ptr, pcid_allc_ptr, pcid, Tracked(&mut *lctx), Tracked(&process_page_lock_perm), Tracked(&pagetable_page_lock_perm),
        Tracked(&l4_page_lock_perm), Tracked(&iommu_table_page_lock_perm), Tracked(&iommu_l4_page_lock_perm),
        Tracked(&parent_lock_perm), Tracked(&current_thread_lock_perm),
    );
    proof { assert(krnl.prc_mp.spec_index(parent_ptr).view().state.view() is Running || krnl.prc_mp.spec_index(parent_ptr).view().state.view() is Zombie) by { reveal(create_process_from_staged_pages_eof_transition_framing); }; }
    release_staged_process_with_iommu_input_locks(
        krnl, Tracked(&mut *lctx), cpu_id, ctn_ptr, parent_ptr, child_ptr, current_thrd_ptr, source_pagetable_ptr,
        target_pagetable_ptr, iommu_table_ptr, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr,
        Tracked(process_page_lock_perm), Tracked(pagetable_page_lock_perm), Tracked(l4_page_lock_perm), Tracked(iommu_table_page_lock_perm),
        Tracked(iommu_l4_page_lock_perm), Tracked(parent_lock_perm),
    );
    proof { reveal(create_process_from_staged_pages_eof_transition_framing); reveal(kernel_thread_quota_4k_changed); }
    end_new_process_publish_step(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, parent_ptr, child_ptr, current_thrd_ptr, pcid_allc_ptr, source_pagetable_ptr,
        target_pagetable_ptr, Some(iommu_table_ptr), source_range, pcid, Tracked(current_thread_lock_perm), Ghost(regs), Ghost(uses_fp), Ghost(edp_idx),
    );
    proof {
        assert(krnl.pt_mp.spec_index(source_pagetable_ptr).view().higher.prc_ptr == parent_ptr) by {
            process_thread_wf_thread_at(old(krnl).prc_mp, old(krnl).thrd_mp, current_thrd_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, current_thrd_ptr);
            process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, parent_ptr);
        };
        pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable_ptr);
    }
    (child_ptr, target_pagetable_ptr, iommu_table_ptr, Tracked(child_lock_perm), Tracked(target_pagetable_lock_perm), Tracked(iommu_table_lock_perm))
}
}
