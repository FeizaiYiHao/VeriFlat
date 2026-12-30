// Module group: `syscall_mmap_4k_read_enter`, `syscall_mmap_4k_read_windows`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal};
use crate::*;
use super::syscall_mmap_4k_fill_enter::mmap_4k_fill_enter;
use super::syscall_mmap_4k_spec::*;
use super::syscall_mmap_4k_trace::*;
use super::syscall_mmap_4k_map_range::mmap_4k_map_leaves_and_finish;
use super::syscall_mmap_4k_precheck::{mmap_4k_precheck, Mmap4kPrecheck};

// ---- syscall_mmap_4k_read_enter.rs ----
verus! {
/// With `cpu_id` and its current `thrd_ptr` write-held since the entry snapshot `entry_lctx` was aligned with and the
/// thread's quota sufficient: read-locks the process pagetable and, if every 2M window of `va_range` exists, holds them all
/// and maps the range with the recorded steps when it is free, or releases every lock and finishes without recording a step
/// when it is not. A range below the first user L4 index finishes as an error. When some window is missing, releases only
/// the pagetable, records the hold step, and enters again to fill with the cpu and thread still held. Returns the result
/// and the state of the section that decided it.
pub(super) fn mmap_4k_try_read_enter(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, va_range: &VaRange4k,
    alloc_ptr_4k: RwLockPageAllocatorPtr, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    Ghost(entry_lctx): Ghost<LocalContext>, Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
) -> (ret: (RetValueType, Ghost<KernelU>))
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).view().len() == 0,
        old(steps).snapshot_k().inv(),
        typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        !(range == 0 || range > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range)),
        *va_range == spec_va_range_4k(va, range),
        va_range.wf(),
        va_range.len > 0,
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, thrd_mp: old(krnl).thrd_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        old(krnl).allc_4k_mp.dom().contains(alloc_ptr_4k),
        old(krnl).prc_mp.dom().contains(prc_ptr),
        !old(krnl).prc_mp.spec_index(prc_ptr).view().zombie,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        old(krnl).prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), old(krnl).thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), old(lctx), thread_lock_perm),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 4 * range,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
        old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
        old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).no_locks_held(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(lctx).lock_phase() is Release,
        final(krnl).all_objects_unlocked(final(lctx)),
        ret.0 == mmap_4k_syscall_result(ret.1.view(), cpu_id, va, range),
        !(mmap_4k_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range) is Success)
            && !(mmap_4k_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range) is ErrorVaInUse) ==> ret.1.view() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
        ret.0 is Success ==> mmap_4k_syscall_trace(final(steps).view(), cpu_id, va, range, Map4kPhase::Read) && ret.1.view() == final(steps).view()[0].old_u
            || mmap_4k_syscall_trace(final(steps).view(), cpu_id, va, range, Map4kPhase::Fill) && ret.1.view() == final(steps).view()[1].old_u,
        ret.0 is Success ==> mmap_4k_syscall_success_mapped(final(krnl), cpu_id, va, range),
        !(ret.0 is Success) ==> final(steps).view().len() == 0 || mmap_4k_syscall_failure_trace(final(steps).view(), cpu_id, va, range) && ret.1.view() == final(steps).view()[1].old_u,
        final(steps).view().len() == 0 ==> ret.0 == mmap_4k_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range),
{
    hide(Set::is_empty);
    assert(!old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed()) by { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); };
    assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
        cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
    };
    let ghost pre_k = *krnl;
    let ghost pre_lctx = *lctx;
    proof { krnl.pt_mp.typed_lock_map_aligned_locked_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr); pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable_ptr); }
    let Tracked(pagetable_lock_perm) = krnl.rlock_pagetable(cpu_id, pagetable_ptr, Tracked(&mut *lctx));
    proof { pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable_ptr); }
    let (user_range, windows_exist) = {
        let pagetable = krnl.pt_mp.borrow_typed(pagetable_ptr, Ghost(lctx.pagetable_lock_map()), Tracked(&*lctx), Tracked(&pagetable_lock_perm));
        if va2index(va).0 < pagetable.higher.kernel_l4_end { (false, false) } else { (true, pagetable.higher.mapping_4k_va_range_windows_exist(va_range)) }
    };
    if !user_range {
        mmap_4k_unlock_read_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, pagetable_ptr, Tracked(pagetable_lock_perm), Tracked(thread_lock_perm),
            Tracked(cpu_lock_perm));
        proof { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); mmap_4k_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, RetValueType::Error, None, None); }
        return (RetValueType::Error, Ghost(kernel_k_to_kernel_u(old(steps).snapshot_k())));
    }
    if !windows_exist {
        proof {
            cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); mmap_4k_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, RetValueType::Success, None, None);
            if old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).locking_thread() is Read {
                let readers = old(steps).snapshot_k().pt_mp.spec_index(pagetable_ptr).locking_thread()->Read_reader_mp;
                assert_maps_equal!(readers.insert(lctx.thread_id(), pagetable_lock_perm.token()).remove(lctx.thread_id()), readers);
            } else {
                assert_sets_equal!(Map::<LockThreadId, LockToken>::empty().insert(lctx.thread_id(), pagetable_lock_perm.token()).remove(lctx.thread_id()).dom(), Set::empty());
            }
        }
        krnl.runlock_pagetable(cpu_id, pagetable_ptr, Tracked(&mut *lctx), Tracked(pagetable_lock_perm));
        let ghost held_k = *krnl;
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            krnl.kernel_step_boundary_nonlock_fields_unchanged(&mut *lctx, &mut *steps);
            assert(mmap_4k_trace_after_hold(steps.view(), cpu_id, *va_range) && steps.view().len() == 1) by {
                kernel_cpu_thread_lock_states_changed_implies_u_step(&old(steps).snapshot_k(), &held_k, &entry_lctx, cpu_id, thrd_ptr, Some(pagetable_ptr));
                mmap_4k_hold_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, prc_ptr, thrd_ptr, va, range);
                mmap_hold_step_from_u(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(held_k), cpu_id, thrd_ptr);
                mmap_4k_trace_hold_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(held_k), cpu_id, *va_range);
            };
            process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, prc_ptr);
            container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
        }
        let ghost did_bdf = kernel_k_to_kernel_u(*krnl);
        let ret = mmap_4k_fill_enter(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, va_range, alloc_ptr_4k, thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr,
            Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
        return (ret, Ghost(did_bdf));
    }
    let ret = mmap_4k_read_lock_windows_and_map(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, va_range, alloc_ptr_4k, thrd_ptr, prc_ptr, ctn_ptr,
        pagetable_ptr, Ghost(entry_lctx), Ghost(pre_k), Ghost(pre_lctx), Tracked(pagetable_lock_perm), Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
    (ret, Ghost(kernel_k_to_kernel_u(old(steps).snapshot_k())))
}
} // verus!

// ---- syscall_mmap_4k_read_windows.rs ----
verus! {
/// With `pagetable_ptr` just read-locked through `pagetable_lock_perm` from `pre_k` and `pre_lctx`, which met the entry
/// conditions of the read section, `va_range` above the kernel L4 entries and every 2M window of it present: holds those
/// windows and maps the range with the recorded steps when it is free, or releases every lock and finishes without recording
/// a step when it is not.
pub(super) fn mmap_4k_read_lock_windows_and_map(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, va: VAddr, range: usize, va_range: &VaRange4k,
    alloc_ptr_4k: RwLockPageAllocatorPtr, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    Ghost(entry_lctx): Ghost<LocalContext>, Ghost(pre_k): Ghost<KernelK>, Ghost(pre_lctx): Ghost<LocalContext>, Tracked(pagetable_lock_perm): Tracked<LockPerm>,
    Tracked(thread_lock_perm): Tracked<LockPerm>, Tracked(cpu_lock_perm): Tracked<LockPerm>,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == pre_lctx.cpu_id(),
        pre_k.inv(),
        pre_lctx.lock_phase() is Acquire,
        typed_lock_maps_aligned(&pre_k, &pre_lctx),
        old(steps).view().len() == 0,
        old(steps).snapshot_k().inv(),
        typed_lock_maps_aligned(&old(steps).snapshot_k(), &entry_lctx),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), &pre_k),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, pre_k.edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), &pre_k),
        !(range == 0 || range > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range)),
        *va_range == spec_va_range_4k(va, range),
        va_range.wf(),
        va_range.len > 0,
        pre_k == (KernelK { cpu_arr: pre_k.cpu_arr, cpu_op: pre_k.cpu_op, thrd_mp: pre_k.thrd_mp, ..old(steps).snapshot_k() }),
        pre_k.cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        pre_k.cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
        pre_k.cpu_arr.spec_index(cpu_id).view().locking_thread() == (RwLockState::Write { thrd_id: pre_lctx.thread_id(), lock_id: cpu_lock_perm.token() }),
        pre_k.cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        pre_k.cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        cpu_lock_perm.state() is WriteLock,
        cpu_lock_perm.thread_id() == pre_lctx.thread_id(),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre_k.cpu_hw_cr3_pcid[cpu_id as int].view() == (pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, pre_k.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        pre_k.ctn_mp.dom().contains(ctn_ptr),
        pre_k.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == alloc_ptr_4k,
        pre_k.allc_4k_mp.dom().contains(alloc_ptr_4k),
        pre_k.prc_mp.dom().contains(prc_ptr),
        !pre_k.prc_mp.spec_index(prc_ptr).view().zombie,
        pre_k.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre_k.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        pre_k.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        pre_k.thrd_mp.dom().contains(thrd_ptr),
        pre_k.thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, thrd_ptr),
        wlock_ensures(old(steps).snapshot_k().thrd_mp.spec_index(thrd_ptr), pre_k.thrd_mp.spec_index(thrd_ptr), old(steps).snapshot_k().thrd_mp.lock_id_by_key(thrd_ptr), &pre_lctx, thread_lock_perm),
        !pre_k.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().prc_pt_ptr == pagetable_ptr,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 4 * range,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
        pre_k.thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
        pre_k.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        !pre_k.thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        pre_k.pt_mp.dom().contains(pagetable_ptr),
        typed_lock_map_contains_mode(pre_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        pre_lctx.cpu_lock_map().dom() =~= set![cpu_id],
        pre_lctx.thread_lock_map().dom() =~= set![thrd_ptr],
        pre_lctx.pagetable_lock_map().dom().is_empty(),
        pre_lctx.pagetable_window_lock_map().dom().is_empty(),
        pre_lctx.page_lock_map().dom().is_empty(),
        pre_lctx.container_lock_map().dom().is_empty(),
        pre_lctx.process_lock_map().dom().is_empty(),
        pre_lctx.endpoint_lock_map().dom().is_empty(),
        pre_lctx.scheduler_lock_map().dom().is_empty(),
        pre_lctx.pcid_allocator_lock_map().dom().is_empty(),
        pre_lctx.pcid_counter_lock_map().dom().is_empty(),
        pre_lctx.cpu_set_lock_map().dom().is_empty(),
        pre_lctx.iommu_table_lock_map().dom().is_empty(),
        pre_lctx.iommu_root_table_lock_map().dom().is_empty(),
        pre_lctx.allocator_quota_4k_lock_map().dom().is_empty(),
        pre_lctx.allocator_cache_4k_lock_map().dom().is_empty(),
        pre_lctx.allocator_global_pool_4k_lock_map().dom().is_empty(),
        pre_lctx.allocator_quota_2m_lock_map().dom().is_empty(),
        pre_lctx.allocator_cache_2m_lock_map().dom().is_empty(),
        pre_lctx.allocator_global_pool_2m_lock_map().dom().is_empty(),
        pre_lctx.allocator_quota_1g_lock_map().dom().is_empty(),
        pre_lctx.allocator_cache_1g_lock_map().dom().is_empty(),
        pre_lctx.allocator_global_pool_1g_lock_map().dom().is_empty(),
        pre_lctx.cpu_offline_flag_lock_map().dom().is_empty(),
        pre_lctx.pcid_needflush_lock_map().dom().is_empty(),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).hidden_leaves_in_locked_windows(),
        old(lctx).cpu_id() == pre_lctx.cpu_id(),
        old(krnl).inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&pre_k, old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(pre_k.edp_mp, old(krnl).edp_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&pre_k, old(krnl)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        *old(krnl) == (KernelK { pt_mp: old(krnl).pt_mp, ..pre_k }),
        old(krnl).pt_mp.unchanged_except(&pre_k.pt_mp, pagetable_ptr),
        old(krnl).pt_mp.lock_id_by_key(pagetable_ptr) == pre_k.pt_mp.lock_id_by_key(pagetable_ptr),
        forall|other_pagetable: RwLockPageTableRoot| #![trigger old(krnl).pt_mp.lock_id_by_key(other_pagetable)] other_pagetable != pagetable_ptr && pre_k.pt_mp.dom().contains(other_pagetable)
            ==> old(krnl).pt_mp.dom().contains(other_pagetable) && old(krnl).pt_mp.lock_id_by_key(other_pagetable) == pre_k.pt_mp.lock_id_by_key(other_pagetable),
        old(lctx).thread_id() == pre_lctx.thread_id(),
        old(lctx).lock_phase() == pre_lctx.lock_phase(),
        rlock_ensures(pre_k.pt_mp.spec_index(pagetable_ptr), old(krnl).pt_mp.spec_index(pagetable_ptr), pre_k.pt_mp.lock_id_by_key(pagetable_ptr), old(lctx), pagetable_lock_perm),
        typed_lock_maps_inserted(&pre_lctx, old(lctx), KernelObjId::PageTable(pagetable_ptr), TypedHeldLock { lock_id: old(krnl).pt_mp.lock_id_by_key(pagetable_ptr), mode: TypedLockMode::Read }),
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.kernel_l4_end <= spec_va2index(va).0,
        old(krnl).pt_mp.spec_index(pagetable_ptr).view().higher.spec_mapping_4k_va_range_windows_exist(va_range),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(krnl).inv(),
        final(lctx).no_locks_held(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(lctx).lock_phase() is Release,
        final(krnl).all_objects_unlocked(final(lctx)),
        ret == mmap_4k_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, va, range),
        ret is Success ==> mmap_4k_syscall_trace(final(steps).view(), cpu_id, va, range, Map4kPhase::Read) && kernel_k_to_kernel_u(old(steps).snapshot_k()) == final(steps).view()[0].old_u,
        ret is Success ==> mmap_4k_syscall_success_mapped(final(krnl), cpu_id, va, range),
        !(ret is Success) ==> final(steps).view().len() == 0,
{
    proof {
        pre_k.pt_mp.typed_lock_map_aligned_locked_at(pre_lctx.pagetable_lock_map(), pre_lctx.thread_id(), pagetable_ptr); pagetable_objects_wf_implies_map_perms_wf(pre_k.pt_mp); pagetable_objects_wf_at(pre_k.pt_mp, pagetable_ptr);
        pagetable_objects_wf_implies_map_perms_wf(krnl.pt_mp); pagetable_objects_wf_at(krnl.pt_mp, pagetable_ptr);
    }
    let ghost unlocked_windows = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks;
    let Tracked(window_perms) = krnl.lock_pagetable_range_windows::<false>(pagetable_ptr, va_range, Tracked(&pagetable_lock_perm), Tracked(&mut *lctx));
    let ghost checked = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    let (precheck, Ghost(found)) = mmap_4k_precheck(krnl, va_range, pagetable_ptr, Tracked(&*lctx), Tracked(&pagetable_lock_perm));
    let ready = match precheck { Mmap4kPrecheck::Ready => true, _ => false };
    if !ready {
        krnl.unlock_pagetable_range_windows::<false>(pagetable_ptr, va_range, Tracked(&pagetable_lock_perm), Tracked(&mut *lctx), Tracked(window_perms));
        proof { assert(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks =~= unlocked_windows); }
        mmap_4k_unlock_read_rejected(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thrd_ptr, pagetable_ptr, Tracked(pagetable_lock_perm), Tracked(thread_lock_perm),
            Tracked(cpu_lock_perm));
        proof { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); mmap_4k_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, RetValueType::ErrorVaInUse, Some(checked), found); }
        return RetValueType::ErrorVaInUse;
    }
    proof { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); mmap_4k_result_from_k(&old(steps).snapshot_k(), cpu_id, va, range, RetValueType::Success, Some(checked), None); }
    krnl.set_thread_syscall_progress(thrd_ptr, Ghost(Some(SyscallProgress::Mmap4k { range: *va_range, mapped: 0, directory: Map4kDirectory::None, phase: Map4kPhase::Read })),
        Tracked(&*lctx), Tracked(&thread_lock_perm));
    let ghost entered_k = *krnl;
    proof {
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, thrd_ptr);
        assert(mmap_4k_trace_after_enter(steps.view(), cpu_id, *va_range, Map4kPhase::Read)) by {
            kernel_cpu_thread_wlocked_pagetable_rlocked_and_progress_changed_implies_u_step(&old(steps).snapshot_k(), &entered_k, &entry_lctx, cpu_id, thrd_ptr, prc_ptr, pagetable_ptr);
            mmap_4k_enter_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, prc_ptr, thrd_ptr);
            mmap_4k_enter_step_from_u(&old(steps).snapshot_k(), kernel_k_to_kernel_u(entered_k), cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, va, range, *va_range,
                Map4kPhase::Read, whole_pagetable(entered_k.pt_mp, entered_k.pt_lower.view(), pagetable_ptr).lower.pt_window_locks);
            mmap_4k_trace_enter_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(entered_k), cpu_id, *va_range, Map4kPhase::Read);
        };
        container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
        broadcast use spec_va_2m_valid_index_roundtrip;
    }
    let ghost entered = steps.view();
    mmap_4k_map_leaves_and_finish(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, va, range, va_range, alloc_ptr_4k, thrd_ptr, prc_ptr, ctn_ptr, pagetable_ptr,
        Ghost(Map4kPhase::Read), Ghost(entered), Tracked(thread_lock_perm), Tracked(pagetable_lock_perm), Tracked(cpu_lock_perm), Tracked(window_perms));
    RetValueType::Success
}
} // verus!
