// Module group: `syscall_iommu_map_4k_leaf_step`, `syscall_iommu_map_4k_exit`, `syscall_iommu_map_4k_range`, `syscall_iommu_map_4k_lock`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::syscall_iommu_map_4k_spec::*;
use super::syscall_iommu_map_4k_directory_step::iommu_map_4k_ensure_l1;
#[cfg(verus_keep_ghost)]
use super::syscall_iommu_map_4k_trace::*;

// ---- syscall_iommu_map_4k_leaf_step.rs ----
verus! {
/// Map page `i` of `va_range` at page `i` of `iova_range`, installing each missing IOMMU directory level first; `k0` and `lctx0`
/// are the state and lock context at the start of the range. Records one directory step per installed level and one leaf step.
pub(super) fn iommu_map_4k_map_one_page(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va_range: &VaRange4k, iova_range: &VaRange4k, i: usize,
    thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot,
    Ghost(k0): Ghost<KernelK>, Ghost(lctx0): Ghost<LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>, Tracked(thread_lock_perm): Tracked<&LockPerm>,
    Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_maps_unchanged(&lctx0, old(lctx)),
        old(lctx).cpu_id() == lctx0.cpu_id(),
        old(lctx).thread_id() == lctx0.thread_id(),
        old(steps).snapshot_k() == *old(krnl),
        i < va_range.len,
        i + 1 <= old(steps).view().len(),
        iommu_map_4k_enter_step_pre(old(steps).view()[0].old_u, cpu_id, *va_range, *iova_range),
        iommu_map_4k_enter_step(old(steps).view()[0].old_u, old(steps).view()[0].new_u, cpu_id, *va_range, *iova_range),
        forall|j: int| #![trigger old(steps).view()[j]] 0 < j < old(steps).view().len() ==> iommu_map_4k_middle_step(old(steps).view()[j], cpu_id),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        index_valid(NUM_CPUS, cpu_id) && cpu_id == lctx0.cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        typed_lock_map_contains_mode(lctx0.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx0.iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        lctx0.cpu_lock_map().dom() == set![cpu_id] && lctx0.thread_lock_map().dom() == set![thrd_ptr],
        lctx0.page_lock_map().dom().is_empty(),
        lctx0.pcid_needflush_lock_map().dom().is_empty() && lctx0.cpu_offline_flag_lock_map().dom().is_empty(),
        lctx0.scheduler_lock_map().dom().is_empty() && lctx0.cpu_set_lock_map().dom().is_empty(),
        lctx0.holds_no_allocator_locks(PageSize::SZ4k) && lctx0.holds_no_allocator_locks(PageSize::SZ2m) && lctx0.holds_no_allocator_locks(PageSize::SZ1g),
        va_range.wf() && iova_range.wf() && iova_range.len == va_range.len,
        va_4k_valid(va_range.view()[i as int]) && va_4k_valid(iova_range.view()[i as int]),
        typed_lock_map_contains_mode(lctx0.pagetable_window_lock_map(), (pagetable_ptr, window_of(va_range.view()[i as int])), TypedLockMode::Write),
        whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).kernel_l4_end() <= spec_v2l4index(va_range.start),
        whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(va_range.view()[i as int]),
        whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).mapping_4k()[va_range.view()[i as int]].present,
        !whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).mapping_4k()[va_range.view()[i as int]].is_io,
        k0.thrd_mp.dom().contains(thrd_ptr) && !thread_is_dangling(k0.thrd_mp.spec_index(thrd_ptr)),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        k0.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        k0.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        k0.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        forall|held_thread: RwLockThreadPtr| #![trigger lctx0.thread_lock_map().dom().contains(held_thread)] lctx0.thread_lock_map().dom().contains(held_thread)
            ==> k0.thrd_mp.spec_index(held_thread).being_killed() || !(k0.thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        !k0.thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        k0.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        k0.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        !(k0.cpu_arr.spec_index(cpu_id).view().view().view().state is Off),
        pagetable_lock_perm.state() is ReadLock && pagetable_lock_perm.thread_id() == lctx0.thread_id(),
        k0.pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(lctx0.thread_id(), pagetable_lock_perm.token()),
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == lctx0.thread_id(),
        iommu_table_lock_perm.state() is WriteLock && iommu_table_lock_perm.thread_id() == lctx0.thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view() == k0.cpu_arr.spec_index(cpu_id).view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == k0.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == k0.cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == k0.cpu_hw_cr3_pcid[cpu_id as int].view(),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view_lock() == k0.prc_mp.spec_index(prc_ptr).view_lock(),
        old(krnl).prc_mp.spec_index(prc_ptr).is_init() == k0.prc_mp.spec_index(prc_ptr).is_init(),
        old(krnl).prc_mp.spec_index(prc_ptr).view() == k0.prc_mp.spec_index(prc_ptr).view(),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == k0.prc_mp.spec_index(prc_ptr).view_rodata(),
        old(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == k0.prc_mp.spec_index(prc_ptr).locking_thread(),
        old(krnl).prc_mp.spec_index(prc_ptr).control() == k0.prc_mp.spec_index(prc_ptr).control(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().uppertree_seq == k0.prc_mp.spec_index(prc_ptr).view().uppertree_seq,
        held_pagetables_unchanged(k0.pt_mp, old(krnl).pt_mp, &lctx0),
        held_pagetable_windows_unchanged(k0.pt_mp, k0.pt_lower.view(), old(krnl).pt_mp, old(krnl).pt_lower.view(), &lctx0),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_allc_cache_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            syscall_progress: old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..k0.thrd_mp.spec_index(thrd_ptr).view()
        }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == k0.thrd_mp.spec_index(thrd_ptr).view().exited,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 3 * (va_range.len - i),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::IommuMap4k { va_range: *va_range, iova_range: *iova_range, mapped: i, directory: Map4kDirectory::None }),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.token() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().prc_ptr == k0.it_mp.spec_index(iommu_table_ptr).view().prc_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        forall|j: int| #![trigger iova_range.view()[j]] i <= j < va_range.len ==> !old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(iova_range.view()[j]),
    ensures
        final(krnl).inv(),
        final(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(&lctx0, final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).snapshot_k() == *final(krnl),
        i + 2 <= final(steps).view().len(),
        final(steps).view()[0] == old(steps).view()[0],
        forall|j: int| #![trigger final(steps).view()[j]] 0 < j < final(steps).view().len() ==> iommu_map_4k_middle_step(final(steps).view()[j], cpu_id),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == k0.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == k0.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == k0.cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == k0.cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == k0.prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == k0.prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == k0.prc_mp.spec_index(prc_ptr).view(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == k0.prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == k0.prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == k0.prc_mp.spec_index(prc_ptr).control(),
        final(krnl).prc_mp.spec_index(prc_ptr).view().uppertree_seq == k0.prc_mp.spec_index(prc_ptr).view().uppertree_seq,
        held_pagetables_unchanged(k0.pt_mp, final(krnl).pt_mp, &lctx0),
        held_pagetable_windows_unchanged(k0.pt_mp, k0.pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), &lctx0),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_allc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..k0.thrd_mp.spec_index(thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == k0.thrd_mp.spec_index(thrd_ptr).view().exited,
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 3 * (va_range.len - (i + 1)),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::IommuMap4k { va_range: *va_range, iova_range: *iova_range, mapped: (i + 1) as usize, directory: Map4kDirectory::None }),
        thread_lock_perm.token() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.token() == final(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        final(krnl).it_mp.dom().contains(iommu_table_ptr),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().prc_ptr == k0.it_mp.spec_index(iommu_table_ptr).view().prc_ptr,
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        forall|j: int| #![trigger iova_range.view()[j]] i + 1 <= j < va_range.len ==> !final(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(iova_range.view()[j]),
{
    let va = va_range.index(i);
    let iova = iova_range.index(i);
    iommu_map_4k_ensure_l1(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va_range, iova_range, i, thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr, iommu_table_ptr,
        Ghost(k0), Ghost(lctx0), Tracked(thread_lock_perm), Tracked(iommu_table_lock_perm));
    let ghost leaf_start = *krnl;
    let ghost leaf_lctx = *lctx;
    let ghost leaf_steps = steps.view();
    proof {
        spec_va_4k_index_roundtrip_at(va, spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
        spec_va_4k_index_roundtrip_at(window_of(va).va, spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), 0);
        va_range.wf_implies_view_index_is_start_plus_offset(); spec_v2l4index_monotonic(va_range.start, va);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, prc_ptr);
    }
    map_shared_page_into_iommu_4k(krnl, prc_ptr, thrd_ptr, pagetable_ptr, iommu_table_ptr, va, iova, Tracked(&mut *lctx), Tracked(pagetable_lock_perm), Tracked(iommu_table_lock_perm));
    let ghost mapped_k = *krnl;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(iommu_map_4k_progress_after_leaf(krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view())), Tracked(&*lctx),
        Tracked(thread_lock_perm));
    proof {
        let leaf_k = *krnl;
        iommu_map_4k_leaf_step_from_k(&leaf_start, &mapped_k, &leaf_k, &leaf_lctx, cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, iommu_table_ptr);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        iommu_map_4k_trace_push_middle_step(steps.view(), leaf_steps, kernel_k_to_kernel_u(leaf_start), kernel_k_to_kernel_u(leaf_k), cpu_id, *va_range, *iova_range);
    }
}
} // verus!

// ---- syscall_iommu_map_4k_exit.rs ----
verus! {
/// After the whole range is mapped, clear progress, release the windows and every IOMMU-map lock, and record the exit step;
/// `k0` and `lctx0` are the state and lock context at the start of the range.
pub(super) fn iommu_map_4k_exit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va_range: &VaRange4k, iova_range: &VaRange4k,
    thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot, Ghost(k0): Ghost<KernelK>,
    Ghost(lctx0): Ghost<LocalContext>, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(process_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>,
    Tracked(pagetable_lock_perm): Tracked<LockPerm>, Tracked(iommu_table_lock_perm): Tracked<LockPerm>, Tracked(window_perms): Tracked<Map<WindowVa, LockPerm>>,
)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_maps_unchanged(&lctx0, old(lctx)),
        old(lctx).cpu_id() == lctx0.cpu_id(),
        old(lctx).thread_id() == lctx0.thread_id(),
        old(steps).snapshot_k() == *old(krnl),
        va_range.len + 1 <= old(steps).view().len(),
        iommu_map_4k_enter_step_pre(old(steps).view()[0].old_u, cpu_id, *va_range, *iova_range),
        iommu_map_4k_enter_step(old(steps).view()[0].old_u, old(steps).view()[0].new_u, cpu_id, *va_range, *iova_range),
        forall|j: int| #![trigger old(steps).view()[j]] 0 < j < old(steps).view().len() ==> iommu_map_4k_middle_step(old(steps).view()[j], cpu_id),
        index_valid(NUM_CPUS, cpu_id) && cpu_id == lctx0.cpu_id(),
        typed_lock_map_contains_mode(lctx0.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx0.iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        lctx0.cpu_lock_map().dom() == set![cpu_id],
        lctx0.process_lock_map().dom() == set![prc_ptr],
        lctx0.thread_lock_map().dom() == set![thrd_ptr],
        lctx0.pagetable_lock_map().dom() == set![pagetable_ptr],
        lctx0.iommu_table_lock_map().dom() == set![iommu_table_ptr],
        lctx0.page_lock_map().dom().is_empty() && lctx0.container_lock_map().dom().is_empty() && lctx0.endpoint_lock_map().dom().is_empty(),
        lctx0.pcid_allocator_lock_map().dom().is_empty() && lctx0.iommu_root_table_lock_map().dom().is_empty(),
        lctx0.pcid_counter_lock_map().dom().is_empty(),
        lctx0.pcid_needflush_lock_map().dom().is_empty() && lctx0.cpu_offline_flag_lock_map().dom().is_empty(),
        lctx0.scheduler_lock_map().dom().is_empty() && lctx0.cpu_set_lock_map().dom().is_empty(),
        lctx0.holds_no_allocator_locks(PageSize::SZ4k) && lctx0.holds_no_allocator_locks(PageSize::SZ2m) && lctx0.holds_no_allocator_locks(PageSize::SZ1g),
        va_range.wf() && iova_range.wf() && va_range.len > 0 && iova_range.len == va_range.len,
        *va_range == spec_va_range_4k(va_range.start, va_range.len) && *iova_range == spec_va_range_4k(iova_range.start, iova_range.len),
        whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).kernel_l4_end() <= spec_v2l4index(va_range.start),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        k0.thrd_mp.dom().contains(thrd_ptr) && !thread_is_dangling(k0.thrd_mp.spec_index(thrd_ptr)),
        k0.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        k0.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        !k0.cpu_arr.spec_index(cpu_id).view().being_killed(),
        k0.cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        !k0.prc_mp.spec_index(prc_ptr).being_killed() && !k0.thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        k0.prc_mp.spec_index(prc_ptr).view().state.view() is Running || k0.prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
        !(k0.thrd_mp.spec_index(thrd_ptr).view().state is IPC_TRANSIT) && !(k0.thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
        k0.cpu_hw_cr3_pcid[cpu_id as int].view() == (k0.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, k0.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == k0.cpu_hw_cr3_pcid[cpu_id as int].view(),
        k0.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        k0.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == lctx0.thread_id(),
        cpu_lock_perm.token() == k0.cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        process_lock_perm.state() is WriteLock && process_lock_perm.thread_id() == lctx0.thread_id(),
        process_lock_perm.token() == k0.prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == lctx0.thread_id(),
        pagetable_lock_perm.state() is ReadLock && pagetable_lock_perm.thread_id() == lctx0.thread_id(),
        k0.pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(lctx0.thread_id(), pagetable_lock_perm.token()),
        iommu_table_lock_perm.state() is WriteLock && iommu_table_lock_perm.thread_id() == lctx0.thread_id(),
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger lctx0.pagetable_window_lock_map().dom().contains((p, w))]
            lctx0.pagetable_window_lock_map().dom().contains((p, w)) == (p == pagetable_ptr && window_perms.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*va_range).contains(w)]
            va_range_2m_windows(*va_range).contains(w) && whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            ==> window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger window_perms.dom().contains(w)]
            window_perms.dom().contains(w) ==> {
                &&& va_range_2m_windows(*va_range).contains(w)
                &&& whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(lctx0.pagetable_window_lock_map(), (pagetable_ptr, w), TypedLockMode::Write)
                &&& window_perms.index(w).state() is WriteLock
                &&& window_perms.index(w).thread_id() == lctx0.thread_id()
                &&& whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).lower.l2_locking_thread(whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                    == (RwLockState::Write { thrd_id: window_perms.index(w).thread_id(), lock_id: window_perms.index(w).token() })
                &&& whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).window_leaves_present(w)
                &&& !whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains((whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).lower.l2_entry_hides_l1(whole_pagetable(k0.pt_mp, k0.pt_lower.view(), pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
        old(krnl).cpu_arr.spec_index(cpu_id).view().view() == k0.cpu_arr.spec_index(cpu_id).view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == k0.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == k0.cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr).view_lock() == k0.prc_mp.spec_index(prc_ptr).view_lock(),
        old(krnl).prc_mp.spec_index(prc_ptr).is_init() == k0.prc_mp.spec_index(prc_ptr).is_init(),
        old(krnl).prc_mp.spec_index(prc_ptr).view() == k0.prc_mp.spec_index(prc_ptr).view(),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == k0.prc_mp.spec_index(prc_ptr).view_rodata(),
        old(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == k0.prc_mp.spec_index(prc_ptr).locking_thread(),
        old(krnl).prc_mp.spec_index(prc_ptr).control() == k0.prc_mp.spec_index(prc_ptr).control(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().uppertree_seq == k0.prc_mp.spec_index(prc_ptr).view().uppertree_seq,
        held_pagetables_unchanged(k0.pt_mp, old(krnl).pt_mp, &lctx0),
        held_pagetable_windows_unchanged(k0.pt_mp, k0.pt_lower.view(), old(krnl).pt_mp, old(krnl).pt_lower.view(), &lctx0),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_allc_cache_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            syscall_progress: old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..k0.thrd_mp.spec_index(thrd_ptr).view()
        }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == k0.thrd_mp.spec_index(thrd_ptr).view().exited,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::IommuMap4k { va_range: *va_range, iova_range: *iova_range, mapped: va_range.len, directory: Map4kDirectory::None }),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.token() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view()[0] == old(steps).view()[0],
        iommu_map_4k_syscall_trace(final(steps).view(), cpu_id, va_range.start, iova_range.start, va_range.len),
        va_range.len + 2 <= final(steps).view().len(),
{
    hide(Set::is_empty);
    let ghost exit_start = *krnl;
    let ghost exit_steps = steps.view();
    let ghost exit_lctx = *lctx;
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(None), Tracked(&*lctx), Tracked(&thread_lock_perm));
    krnl.unlock_pagetable_range_existing_windows::<false>(pagetable_ptr, va_range, Tracked(&pagetable_lock_perm), Tracked(&mut *lctx), Tracked(window_perms));
    krnl.wunlock_iommu_table(iommu_table_ptr, Tracked(&mut *lctx), Tracked(iommu_table_lock_perm));
    let ghost pt_before_runlock = krnl.pt_mp.spec_index(pagetable_ptr).locking_thread();
    krnl.runlock_pagetable(cpu_id, pagetable_ptr, Tracked(&mut *lctx), Tracked(pagetable_lock_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        process_thread_wf_thread_at(exit_start.prc_mp, exit_start.thrd_mp, thrd_ptr); cpu_op_wf_at(exit_start.cpu_op.view().view(), exit_start.cpu_arr, cpu_id);
        process_pagetable_wf_process_at(exit_start.prc_mp, exit_start.pt_mp, prc_ptr); process_iommu_table_wf_process_at(exit_start.prc_mp, exit_start.it_mp, prc_ptr);
        iommu_map_4k_exit_step_from_k(&exit_start, &*krnl, &exit_lctx, cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, iommu_table_ptr);
        steps.end_kernel_step_thread_syscall_progress_changed(&*krnl, &*lctx, thrd_ptr);
        iommu_map_4k_trace_exit(steps.view(), exit_steps, kernel_k_to_kernel_u(exit_start), kernel_k_to_kernel_u(*krnl), cpu_id, *va_range, *iova_range);
    }
}
} // verus!

// ---- syscall_iommu_map_4k_range.rs ----
verus! {
/// Map page `i` of `va_range` at page `i` of `iova_range` for every `i`, installing each missing IOMMU directory level first,
/// then clear progress, release the windows and every IOMMU-map lock, and record the exit step.
pub(super) fn iommu_map_4k_map_range_and_exit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va_range: &VaRange4k, iova_range: &VaRange4k,
    thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot,
    Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(process_lock_perm): Tracked<LockPerm>, Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(pagetable_lock_perm): Tracked<LockPerm>,
    Tracked(iommu_table_lock_perm): Tracked<LockPerm>, Tracked(window_perms): Tracked<Map<WindowVa, LockPerm>>,
)
    requires
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        old(steps).view().len() == 1,
        iommu_map_4k_enter_step_pre(old(steps).view()[0].old_u, cpu_id, *va_range, *iova_range),
        iommu_map_4k_enter_step(old(steps).view()[0].old_u, old(steps).view()[0].new_u, cpu_id, *va_range, *iova_range),
        index_valid(NUM_CPUS, cpu_id) && cpu_id == old(lctx).cpu_id(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
        forall|j: int| #![trigger va_range.view()[j]] 0 <= j < va_range.len ==> {
            &&& va_4k_valid(va_range.view()[j])
            &&& old(lctx).pagetable_window_lock_map().dom().contains((pagetable_ptr, window_of(va_range.view()[j])))
        },
        forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < iova_range.len ==> va_4k_valid(iova_range.view()[j]),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 3 * va_range.len,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::IommuMap4k { va_range: *va_range, iova_range: *iova_range, mapped: 0, directory: Map4kDirectory::None }),
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        va_range.wf() && iova_range.wf() && va_range.len > 0 && iova_range.len == va_range.len,
        *va_range == spec_va_range_4k(va_range.start, va_range.len) && *iova_range == spec_va_range_4k(iova_range.start, iova_range.len),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).kernel_l4_end() <= spec_v2l4index(va_range.start),
        forall|j: int| #![trigger va_range.view()[j]] 0 <= j < va_range.len ==> {
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(va_range.view()[j])
            &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k()[va_range.view()[j]].present
            &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k()[va_range.view()[j]].is_io
        },
        forall|j: int| #![trigger iova_range.view()[j]] 0 <= j < iova_range.len ==> !old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(iova_range.view()[j]),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        old(lctx).cpu_lock_map().dom() == set![cpu_id],
        old(lctx).process_lock_map().dom() == set![prc_ptr],
        old(lctx).thread_lock_map().dom() == set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom() == set![pagetable_ptr],
        old(lctx).iommu_table_lock_map().dom() == set![iommu_table_ptr],
        old(lctx).page_lock_map().dom().is_empty() && old(lctx).container_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty() && old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty() && old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        !(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Off),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        !(old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is IPC_TRANSIT) && !(old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
        forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
            ==> old(krnl).thrd_mp.spec_index(held_thread).being_killed() || !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        !old(krnl).prc_mp.spec_index(prc_ptr).being_killed(),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view()
            == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        process_lock_perm.state() is WriteLock && process_lock_perm.thread_id() == old(lctx).thread_id(),
        process_lock_perm.token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        pagetable_lock_perm.state() is ReadLock && pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_mp.contains_pair(old(lctx).thread_id(), pagetable_lock_perm.token()),
        iommu_table_lock_perm.state() is WriteLock && iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.token() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        forall|p: RwLockPageTableRoot, w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((p, w))]
            old(lctx).pagetable_window_lock_map().dom().contains((p, w)) == (p == pagetable_ptr && window_perms.dom().contains(w)),
        forall|w: WindowVa| #![trigger va_range_2m_windows(*va_range).contains(w)]
            va_range_2m_windows(*va_range).contains(w) && whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
            ==> window_perms.dom().contains(w),
        forall|w: WindowVa| #![trigger window_perms.dom().contains(w)]
            window_perms.dom().contains(w) ==> {
                &&& va_range_2m_windows(*va_range).contains(w)
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some
                &&& typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (pagetable_ptr, w), TypedLockMode::Write)
                &&& window_perms.index(w).state() is WriteLock
                &&& window_perms.index(w).thread_id() == old(lctx).thread_id()
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_locking_thread(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
                        == (RwLockState::Write { thrd_id: window_perms.index(w).thread_id(), lock_id: window_perms.index(w).token() })
                &&& whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_leaves_present(w)
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains((
                    whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va)))
                &&& !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).window_l2_page(spec_v2l4index(w.va), spec_v2l3index(w.va)), spec_v2l2index(w.va))
            },
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view()[0] == old(steps).view()[0],
        iommu_map_4k_syscall_trace(final(steps).view(), cpu_id, va_range.start, iova_range.start, va_range.len),
        va_range.len + 2 <= final(steps).view().len(),
{
    hide(Set::is_empty);
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    let range = va_range.len;
    let mut i: usize = 0;
    proof {
        krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), iommu_table_ptr);
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr);
    }
    #[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
    while i < range
        invariant
            krnl.inv(),
            lctx.lock_phase() is Acquire,
            typed_lock_maps_aligned(krnl, lctx),
            typed_lock_maps_unchanged(old(lctx), lctx),
            lctx.cpu_id() == old(lctx).cpu_id(),
            lctx.thread_id() == old(lctx).thread_id(),
            steps.snapshot_k() == *krnl,
            0 <= i <= range,
            i + 1 <= steps.view().len(),
            steps.view()[0] == old(steps).view()[0],
            forall|j: int| #![trigger steps.view()[j]] 0 < j < steps.view().len() ==> iommu_map_4k_middle_step(steps.view()[j], cpu_id),
            held_locks_order_below(krnl, lctx, ALLOCATOR_CACHE_4K_MAJOR),
            krnl.cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
            krnl.cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
            krnl.cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
            krnl.prc_mp.dom().contains(prc_ptr),
            krnl.prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
            krnl.prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
            krnl.prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view(),
            krnl.prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
            krnl.prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
            krnl.prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
            krnl.prc_mp.spec_index(prc_ptr).view().uppertree_seq == old(krnl).prc_mp.spec_index(prc_ptr).view().uppertree_seq,
            held_pagetables_unchanged(old(krnl).pt_mp, krnl.pt_mp, old(lctx)),
            held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), krnl.pt_mp, krnl.pt_lower.view(), old(lctx)),
            krnl.thrd_mp.dom().contains(thrd_ptr),
            krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
                quota_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_allc_cache_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
                syscall_progress: krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
            }),
            krnl.thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
            !krnl.thrd_mp.spec_index(thrd_ptr).being_killed(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 3 * (range - i),
            krnl.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            krnl.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
                == Some(SyscallProgress::IommuMap4k { va_range: *va_range, iova_range: *iova_range, mapped: i, directory: Map4kDirectory::None }),
            thread_lock_perm.token() == krnl.thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            iommu_table_lock_perm.token() == krnl.it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
            krnl.it_mp.dom().contains(iommu_table_ptr),
            krnl.it_mp.spec_index(iommu_table_ptr).view().prc_ptr == old(krnl).it_mp.spec_index(iommu_table_ptr).view().prc_ptr,
            krnl.it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
            forall|j: int| #![trigger iova_range.view()[j]] i <= j < range ==> !krnl.it_mp.spec_index(iommu_table_ptr).view().mapping_4k().dom().contains(iova_range.view()[j]),
        decreases range - i,
    {
        proof { assert(krnl.cpu_op.view().view()[cpu_id as int] is InStep) by { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }; }
        iommu_map_4k_map_one_page(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va_range, iova_range, i, thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr, iommu_table_ptr,
            Ghost(*old(krnl)), Ghost(*old(lctx)), Tracked(&pagetable_lock_perm), Tracked(&thread_lock_perm), Tracked(&iommu_table_lock_perm));
        i = i + 1;
    }
    iommu_map_4k_exit(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va_range, iova_range, thrd_ptr, prc_ptr, pagetable_ptr, iommu_table_ptr, Ghost(*old(krnl)),
        Ghost(*old(lctx)), Tracked(cpu_lock_perm), Tracked(process_lock_perm), Tracked(thread_lock_perm), Tracked(pagetable_lock_perm), Tracked(iommu_table_lock_perm), Tracked(window_perms));
}
} // verus!

// ---- syscall_iommu_map_4k_lock.rs ----
verus! {
pub(super) struct IommuMap4kThreadLocked {
    pub ctn_ptr: RwLockContainerPtr, pub prc_ptr: RwLockProcessPtr, pub thrd_ptr: RwLockThreadPtr,
    pub cpu_lock_perm: Tracked<LockPerm>, pub prc_lock_perm: Tracked<LockPerm>, pub thrd_lock_perm: Tracked<LockPerm>,
}

/// Write-locks cpu `cpu_id` and its running process and thread, rejecting an idle cpu and a killed process or thread with every
/// lock released and no step; otherwise returns the three locks held.
pub(super) fn iommu_map_4k_lock_running_thread(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr,
    iova: VAddr, range: usize) -> (ret: Result<IommuMap4kThreadLocked, RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        !(range == 0 || range > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range) || !spec_va_4k_valid(iova)
            || iova >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(iova, range)),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ret is Err ==> ({
            &&& ret->Err_0 == iommu_map_4k_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, va, iova, range)
            &&& !(ret->Err_0 is Success)
            &&& final(lctx).lock_phase() is Release
            &&& final(lctx).no_locks_held()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view() == old(steps).view()
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            let cpu = final(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
            let thread = final(krnl).thrd_mp.spec_index(e.thrd_ptr).view();
            &&& *final(steps) == *old(steps)
            &&& final(lctx).lock_phase() is Acquire
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).process_lock_map().dom() =~= set![e.prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thrd_ptr]
            &&& final(lctx).container_lock_map().dom().is_empty()
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_lock_map().dom().is_empty()
            &&& final(lctx).iommu_table_lock_map().dom().is_empty()
            &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ2m)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.prc_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thrd_ptr, TypedLockMode::Write)
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.cpu_lock_perm.view().token() })
            &&& !old(krnl).cpu_arr.spec_index(cpu_id).view().locked()
            &&& cpu == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info()
            &&& final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& wlock_ensures(old(krnl).prc_mp.spec_index(e.prc_ptr), final(krnl).prc_mp.spec_index(e.prc_ptr), old(krnl).prc_mp.lock_id_by_key(e.prc_ptr), final(lctx), e.prc_lock_perm.view())
            &&& wlock_ensures(old(krnl).thrd_mp.spec_index(e.thrd_ptr), final(krnl).thrd_mp.spec_index(e.thrd_ptr), old(krnl).thrd_mp.lock_id_by_key(e.thrd_ptr), final(lctx), e.thrd_lock_perm.view())
            &&& cpu.state is Running && !final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()
            &&& cpu.current_prc == Some(e.prc_ptr) && cpu.current_thrd == Some(e.thrd_ptr) && cpu.owning_ctn == e.ctn_ptr
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& final(krnl).ctn_mp.dom().contains(e.ctn_ptr)
            &&& final(krnl).prc_mp.dom().contains(e.prc_ptr) && !final(krnl).prc_mp.spec_index(e.prc_ptr).being_killed()
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view().state.view() is Running || final(krnl).prc_mp.spec_index(e.prc_ptr).view().state.view() is Zombie
            &&& final(krnl).thrd_mp.dom().contains(e.thrd_ptr) && !final(krnl).thrd_mp.spec_index(e.thrd_ptr).being_killed()
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.prc_ptr && thread.owning_ctn == e.ctn_ptr
            &&& thread.syscall_progress.view() is None && thread.free_quota_pending_empty() && thread.temp_alloc_empty() && thread.reserved_pcid.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.thrd_ptr).view().exited.view()
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
            &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
            &&& final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, e.prc_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.thrd_ptr)
        }),
{
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof { iommu_map_4k_result_from_k(&*old(krnl), cpu_id, va, iova, range, RetValueType::CpuIdle); }
        return Err(RetValueType::CpuIdle);
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    proof {
        container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
    }
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let prc_ptr = cpu.current_process().unwrap();
    let thrd_ptr = cpu.current_thread().unwrap();
    let ctn_ptr = cpu.owning_container();
    proof { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc, thrd_ptr); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); }
    let process_res = krnl.wlock_process_unless_killed(prc_ptr, Ghost(cpu_id), Tracked(&mut *lctx));
    if process_res.is_none() {
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, None, Some(prc_ptr), None, None, None, None);
            iommu_map_4k_result_from_k(&*old(krnl), cpu_id, va, iova, range, RetValueType::ErrorProcessKilled);
        }
        return Err(RetValueType::ErrorProcessKilled);
    }
    let Tracked(process_lock_perm) = process_res.unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, None, Some(prc_ptr), Some(thrd_ptr), None, None, None);
            iommu_map_4k_result_from_k(&*old(krnl), cpu_id, va, iova, range, RetValueType::ErrorThreadKilled);
        }
        return Err(RetValueType::ErrorThreadKilled);
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    Ok(IommuMap4kThreadLocked {
        ctn_ptr, prc_ptr, thrd_ptr, cpu_lock_perm: Tracked(cpu_lock_perm), prc_lock_perm: Tracked(process_lock_perm), thrd_lock_perm: Tracked(thread_lock_perm),
    })
}
} // verus!
