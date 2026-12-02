use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept;
use super::syscall_iommu_map_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_iommu_map_4k_trace::*;

verus! {
/// Install the missing IOMMU directory page `level` on the path of `indices` from a freshly allocated 4K page, charged to the
/// running thread's quota; the section is one directory step.
pub(super) fn iommu_map_4k_install_directory(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, level: MissingPageTableLevel, cpu_id: CpuId,
    va_range: Ghost<VaRange4K>, iova_range: Ghost<VaRange4K>, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr,
    pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot, indices: (L4Index, L3Index, L2Index), Tracked(thread_lock_perm): Tracked<&LockPerm>,
    Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        old(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 1,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
        thread_lock_perm.state() is WriteLock && thread_lock_perm.thread_id() == old(lctx).thread_id(),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pagetable == pagetable_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).view().iommu_table == Some(iommu_table_ptr),
        iommu_table_lock_perm.state() is WriteLock && iommu_table_lock_perm.thread_id() == old(lctx).thread_id(),
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(lctx).page_lock_map().dom().is_empty(),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        pei_valid(indices.0) && pei_valid(indices.1) && pei_valid(indices.2),
        ({
            let progress = old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view();
            &&& progress is Some && progress->Some_0 is IommuMap4k
            &&& progress->Some_0->IommuMap4k_va_range == va_range.view() && progress->Some_0->IommuMap4k_iova_range == iova_range.view()
            &&& progress->Some_0->IommuMap4k_mapped < progress->Some_0->IommuMap4k_iova_range.len
            &&& mmap_4k_directory_rank(progress->Some_0->IommuMap4k_directory) < mmap_4k_directory_rank(mmap_4k_installed_directory(level))
        }),
        match level {
            MissingPageTableLevel::L4 => old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l4(indices.0) is None,
            MissingPageTableLevel::L3 => {
                &&& old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l4(indices.0) is Some
                &&& old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1) is None
            },
            MissingPageTableLevel::L2 => {
                &&& old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1) is Some
                &&& old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is None
            },
        },
        old(steps).view().len() >= 1,
        iommu_map_4k_enter_step_pre(old(steps).view()[0].old_u, cpu_id, va_range.view(), iova_range.view()),
        iommu_map_4k_enter_step(old(steps).view()[0].old_u, old(steps).view()[0].new_u, cpu_id, va_range.view(), iova_range.view()),
        forall|j: int| #![trigger old(steps).view()[j]] 0 < j < old(steps).view().len() ==> iommu_map_4k_range_step(old(steps).view()[j], cpu_id),
    ensures
        other_threads_holdings_kept(final(steps).snapshot_k(), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(old(lctx), final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view().len() == old(steps).view().len() + 1,
        final(steps).view()[0] == old(steps).view()[0],
        forall|j: int| #![trigger final(steps).view()[j]] 0 < j < final(steps).view().len() ==> iommu_map_4k_range_step(final(steps).view()[j], cpu_id),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        index_valid(NUM_CPUS, old(lctx).cpu_id()) ==> final(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view() == old(krnl).cpu_hw_cr3_pcid[old(lctx).cpu_id() as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        final(krnl).thrd_mp.dom().contains(thrd_ptr),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_alloc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k,
            syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited,
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k == old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k - 1,
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            == iommu_map_4k_progress_after_directory(old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), level),
        thread_lock_perm.lock_id() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.lock_id() == final(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        final(krnl).it_mp.dom().contains(iommu_table_ptr),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().proc_ptr == old(krnl).it_mp.spec_index(iommu_table_ptr).view().proc_ptr,
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k() == old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k(),
        final(krnl).prc_mp.dom().contains(prc_ptr),
        final(krnl).prc_mp.spec_index(prc_ptr).view_lock() == old(krnl).prc_mp.spec_index(prc_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(prc_ptr).is_init() == old(krnl).prc_mp.spec_index(prc_ptr).is_init(),
        final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view(),
        final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control(),
        final(krnl).prc_mp.spec_index(prc_ptr).view().uppertree_seq == old(krnl).prc_mp.spec_index(prc_ptr).view().uppertree_seq,
        match level {
            MissingPageTableLevel::L4 => {
                &&& final(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l4(indices.0) is Some
                &&& final(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1) is None
            },
            MissingPageTableLevel::L3 => {
                &&& final(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1) is Some
                &&& final(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is None
            },
            MissingPageTableLevel::L2 => final(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some,
        },
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    let ghost entry_lctx = *lctx;
    assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, lctx.thread_id()); };
    let (pg_ptr, Tracked(page_lock_perm)) = allocate_free_4k_page(krnl, thrd_ptr, ctn_ptr, cpu_id, Tracked(&mut *lctx), Tracked(&mut *steps), Tracked(thread_lock_perm));
    let pg_idx = page_ptr2page_index(pg_ptr);
    let ghost staged_page_lock_id = krnl.pg_arr.lock_id_by_index(pg_idx);
    let ghost section_start = *krnl;
    let ghost section_lctx = *lctx;
    let ghost before_steps = steps.view();
    proof { process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr); process_iommu_table_wf_process_at(krnl.prc_mp, krnl.it_mp, prc_ptr); }
    install_staged_4k_iommu_table_page(krnl, level, pg_ptr, thrd_ptr, prc_ptr, ctn_ptr, iommu_table_ptr, indices, Tracked(&mut *lctx), Tracked(&page_lock_perm),
        Tracked(thread_lock_perm), Tracked(iommu_table_lock_perm));
    krnl.wunlock_page(pg_idx, Tracked(&mut *lctx), Tracked(page_lock_perm));
    proof {
        let installed_k = *krnl;
        assert(typed_lock_maps_unchanged(&entry_lctx, lctx)) by {
            broadcast use typed_lock_map_insert_absent_then_remove_implies_unchanged;
            map_insert_twice_implies_eq_last_insert(entry_lctx.page_lock_map(), pg_idx, TypedHeldLock { lock_id: staged_page_lock_id, mode: TypedLockMode::Write },
                TypedHeldLock { lock_id: krnl.pg_arr.lock_id_by_index(pg_idx), mode: TypedLockMode::Write });
        };
        section_start.thrd_mp.typed_lock_map_aligned_write_at(section_lctx.thread_lock_map(), section_lctx.thread_id(), thrd_ptr);
        installed_k.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
        assert(kernel_thread_quota_4k_changed(&section_start, krnl, thrd_ptr, -1)) by { reveal(kernel_thread_quota_4k_changed); };
        assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, lctx.thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        krnl.kernel_step_boundary_thread_quota_4k_changed(&mut *lctx, &mut *steps, thrd_ptr, -1);
        iommu_map_4k_directory_step_from_k(&section_start, &installed_k, &section_lctx, cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, iommu_table_ptr, level);
        iommu_map_4k_trace_push_range_step(steps.view(), before_steps, kernel_k_to_kernel_u(section_start), kernel_k_to_kernel_u(installed_k), cpu_id, va_range.view(), iova_range.view());
    }
}

/// Below a linked L4 entry of `indices`, the path of page `i` of `iova_range`: install the missing L3 directory when
/// `!l3_present` and the missing L2 directory when `!l2_present`, recording at most two directory steps.
fn iommu_map_4k_ensure_l1_below_l4(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va_range: &VaRange4K, iova_range: &VaRange4K, i: usize,
    thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot,
    indices: (L4Index, L3Index, L2Index, L1Index), l3_present: bool, l2_present: bool,
    Ghost(k0): Ghost<KernelK>, Ghost(lctx0): Ghost<LocalContext>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        old(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_maps_unchanged(&lctx0, old(lctx)),
        old(lctx).cpu_id() == lctx0.cpu_id(),
        old(lctx).thread_id() == lctx0.thread_id(),
        old(steps).snapshot_k() == *old(krnl),
        i < va_range.len,
        i + 1 <= old(steps).view().len() <= 4 * i + 2,
        iommu_map_4k_enter_step_pre(old(steps).view()[0].old_u, cpu_id, *va_range, *iova_range),
        iommu_map_4k_enter_step(old(steps).view()[0].old_u, old(steps).view()[0].new_u, cpu_id, *va_range, *iova_range),
        forall|j: int| #![trigger old(steps).view()[j]] 0 < j < old(steps).view().len() ==> iommu_map_4k_range_step(old(steps).view()[j], cpu_id),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        index_valid(NUM_CPUS, cpu_id) && cpu_id == lctx0.cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        typed_lock_map_contains_mode(lctx0.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx0.iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        lctx0.page_lock_map().dom().is_empty(),
        va_range.wf() && iova_range.wf() && iova_range.len == va_range.len,
        va_4k_valid(iova_range.view()[i as int]),
        k0.thrd_mp.dom().contains(thrd_ptr) && !thread_is_dangling(k0.thrd_mp.spec_index(thrd_ptr)),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        k0.thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr,
        k0.thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        k0.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
        k0.prc_mp.spec_index(prc_ptr).view().pagetable == pagetable_ptr,
        k0.prc_mp.spec_index(prc_ptr).view().iommu_table == Some(iommu_table_ptr),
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
            quota_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_alloc_cache_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k,
            syscall_progress: old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..k0.thrd_mp.spec_index(thrd_ptr).view()
        }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == k0.thrd_mp.spec_index(thrd_ptr).view().exited,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k + 1 >= 3 * (va_range.len - i),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        ({
            let progress = old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view();
            &&& progress is Some && progress->Some_0 is IommuMap4k
            &&& progress->Some_0->IommuMap4k_va_range == *va_range && progress->Some_0->IommuMap4k_iova_range == *iova_range && progress->Some_0->IommuMap4k_mapped == i
            &&& mmap_4k_directory_rank(progress->Some_0->IommuMap4k_directory) <= 1
        }),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().proc_ptr == k0.it_mp.spec_index(iommu_table_ptr).view().proc_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        indices == spec_va2index(iova_range.view()[i as int]) && pei_valid(indices.0) && pei_valid(indices.1) && pei_valid(indices.2),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l4(indices.0) is Some,
        l3_present == (old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l3(indices.0, indices.1) is Some),
        l2_present ==> l3_present,
        l3_present ==> l2_present == (old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(indices.0, indices.1, indices.2) is Some),
    ensures
        l3_present && l2_present ==> other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(&lctx0, final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).snapshot_k() == *final(krnl),
        i + 1 <= final(steps).view().len() <= 4 * i + 4,
        final(steps).view()[0] == old(steps).view()[0],
        forall|j: int| #![trigger final(steps).view()[j]] 0 < j < final(steps).view().len() ==> iommu_map_4k_range_step(final(steps).view()[j], cpu_id),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == k0.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == k0.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == k0.cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == k0.cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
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
            quota_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_alloc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k,
            syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..k0.thrd_mp.spec_index(thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == k0.thrd_mp.spec_index(thrd_ptr).view().exited,
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 3 * (va_range.len - (i + 1)),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        ({
            let progress = final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view();
            &&& progress is Some && progress->Some_0 is IommuMap4k
            &&& progress->Some_0->IommuMap4k_va_range == *va_range && progress->Some_0->IommuMap4k_iova_range == *iova_range && progress->Some_0->IommuMap4k_mapped == i
        }),
        thread_lock_perm.lock_id() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.lock_id() == final(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        final(krnl).it_mp.dom().contains(iommu_table_ptr),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().proc_ptr == k0.it_mp.spec_index(iommu_table_ptr).view().proc_ptr,
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k() == old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k(),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(spec_va2index(iova_range.view()[i as int]).0, spec_va2index(iova_range.view()[i as int]).1,
            spec_va2index(iova_range.view()[i as int]).2) is Some,
{
    proof { kernel_invariant_implies_other_threads_holdings_kept_reflexive(*krnl, lctx.thread_id()); }
    if !l3_present {
        iommu_map_4k_install_directory(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), MissingPageTableLevel::L3, cpu_id, Ghost(*va_range), Ghost(*iova_range), thrd_ptr, prc_ptr,
            ctn_ptr, pagetable_ptr, iommu_table_ptr, (indices.0, indices.1, indices.2), Tracked(thread_lock_perm), Tracked(iommu_table_lock_perm));
    }
    if !l2_present {
        iommu_map_4k_install_directory(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), MissingPageTableLevel::L2, cpu_id, Ghost(*va_range), Ghost(*iova_range), thrd_ptr, prc_ptr,
            ctn_ptr, pagetable_ptr, iommu_table_ptr, (indices.0, indices.1, indices.2), Tracked(thread_lock_perm), Tracked(iommu_table_lock_perm));
    }
}

/// Install every missing IOMMU directory level on the path of page `i` of `iova_range` so its L1 page is linked; `k0` and
/// `lctx0` are the state and lock context at the start of the range. Records at most three directory steps.
pub(super) fn iommu_map_4k_ensure_l1(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va_range: &VaRange4K, iova_range: &VaRange4K, i: usize,
    thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot,
    Ghost(k0): Ghost<KernelK>, Ghost(lctx0): Ghost<LocalContext>, Tracked(thread_lock_perm): Tracked<&LockPerm>, Tracked(iommu_table_lock_perm): Tracked<&LockPerm>,
)
    requires
        old(krnl).inv(),
        old(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        typed_lock_maps_unchanged(&lctx0, old(lctx)),
        old(lctx).cpu_id() == lctx0.cpu_id(),
        old(lctx).thread_id() == lctx0.thread_id(),
        old(steps).snapshot_k() == *old(krnl),
        i < va_range.len,
        i + 1 <= old(steps).view().len() <= 4 * i + 1,
        iommu_map_4k_enter_step_pre(old(steps).view()[0].old_u, cpu_id, *va_range, *iova_range),
        iommu_map_4k_enter_step(old(steps).view()[0].old_u, old(steps).view()[0].new_u, cpu_id, *va_range, *iova_range),
        forall|j: int| #![trigger old(steps).view()[j]] 0 < j < old(steps).view().len() ==> iommu_map_4k_range_step(old(steps).view()[j], cpu_id),
        held_locks_order_below(old(krnl), old(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        index_valid(NUM_CPUS, cpu_id) && cpu_id == lctx0.cpu_id(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        typed_lock_map_contains_mode(lctx0.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx0.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx0.iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
        lctx0.page_lock_map().dom().is_empty(),
        va_range.wf() && iova_range.wf() && iova_range.len == va_range.len,
        va_4k_valid(iova_range.view()[i as int]),
        k0.thrd_mp.dom().contains(thrd_ptr) && !thread_is_dangling(k0.thrd_mp.spec_index(thrd_ptr)),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        k0.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        k0.thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr,
        k0.thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        k0.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_clean(),
        k0.prc_mp.spec_index(prc_ptr).view().pagetable == pagetable_ptr,
        k0.prc_mp.spec_index(prc_ptr).view().iommu_table == Some(iommu_table_ptr),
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
            quota_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_alloc_cache_4k: old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k,
            syscall_progress: old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..k0.thrd_mp.spec_index(thrd_ptr).view()
        }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == k0.thrd_mp.spec_index(thrd_ptr).view().exited,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 3 * (va_range.len - i),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            == Some(SyscallProgress::IommuMap4k { va_range: *va_range, iova_range: *iova_range, mapped: i, directory: Mmap4kDirectory::None }),
        thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.lock_id() == old(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        old(krnl).it_mp.dom().contains(iommu_table_ptr),
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().proc_ptr == k0.it_mp.spec_index(iommu_table_ptr).view().proc_ptr,
        old(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
    ensures
        {
            let idx = spec_va2index(iova_range.view()[i as int]);
            old(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(idx.0, idx.1, idx.2) is Some ==>
                other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id())
        },
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Acquire,
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        typed_lock_maps_unchanged(&lctx0, final(lctx)),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(steps).snapshot_k() == *final(krnl),
        i + 1 <= final(steps).view().len() <= 4 * i + 4,
        final(steps).view()[0] == old(steps).view()[0],
        forall|j: int| #![trigger final(steps).view()[j]] 0 < j < final(steps).view().len() ==> iommu_map_4k_range_step(final(steps).view()[j], cpu_id),
        held_locks_order_below(final(krnl), final(lctx), ALLOCATOR_CACHE_4K_MAJOR),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == k0.cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == k0.cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == k0.cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == k0.cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).cpu_op.view().view()[cpu_id as int] == old(krnl).cpu_op.view().view()[cpu_id as int],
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
            quota_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_alloc_cache_4k: final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_cache_4k,
            syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..k0.thrd_mp.spec_index(thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited == k0.thrd_mp.spec_index(thrd_ptr).view().exited,
        !final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 3 * (va_range.len - (i + 1)),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        ({
            let progress = final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view();
            &&& progress is Some && progress->Some_0 is IommuMap4k
            &&& progress->Some_0->IommuMap4k_va_range == *va_range && progress->Some_0->IommuMap4k_iova_range == *iova_range && progress->Some_0->IommuMap4k_mapped == i
        }),
        thread_lock_perm.lock_id() == final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        iommu_table_lock_perm.lock_id() == final(krnl).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
        final(krnl).it_mp.dom().contains(iommu_table_ptr),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().proc_ptr == k0.it_mp.spec_index(iommu_table_ptr).view().proc_ptr,
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k() == old(krnl).it_mp.spec_index(iommu_table_ptr).view().mapping_4k(),
        final(krnl).it_mp.spec_index(iommu_table_ptr).view().spec_resolve_mapping_l2(spec_va2index(iova_range.view()[i as int]).0, spec_va2index(iova_range.view()[i as int]).1,
            spec_va2index(iova_range.view()[i as int]).2) is Some,
{
    let iova = iova_range.index(i);
    let indices = va2index(iova);
    proof {
        krnl.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), iommu_table_ptr);
        iommu_table_perms_wf_implies_map_perms_wf(krnl.it_mp); iommu_table_perms_wf_at(krnl.it_mp, iommu_table_ptr);
    }
    let (l4_present, l3_present, l2_present) = {
        let it = krnl.it_mp.borrow_typed(iommu_table_ptr, Ghost(lctx.iommu_table_lock_map()), Tracked(&*lctx), Tracked(iommu_table_lock_perm));
        match it.get_entry_l4(indices.0) {
            None => (false, false, false),
            Some(l4) => match it.get_entry_l3(indices.0, indices.1, &l4) {
                None => (true, false, false),
                Some(l3) => (true, true, it.get_entry_l2(indices.0, indices.1, indices.2, &l3).is_some()),
            },
        }
    };
    if !l4_present {
        iommu_map_4k_install_directory(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), MissingPageTableLevel::L4, cpu_id, Ghost(*va_range), Ghost(*iova_range), thrd_ptr, prc_ptr,
            ctn_ptr, pagetable_ptr, iommu_table_ptr, (indices.0, indices.1, indices.2), Tracked(thread_lock_perm), Tracked(iommu_table_lock_perm));
    }
    iommu_map_4k_ensure_l1_below_l4(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va_range, iova_range, i, thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr,
        iommu_table_ptr, indices, l3_present, l2_present, Ghost(k0), Ghost(lctx0), Tracked(thread_lock_perm), Tracked(iommu_table_lock_perm));
}
} // verus!
