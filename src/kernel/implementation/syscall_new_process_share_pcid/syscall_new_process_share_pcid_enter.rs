use vstd::prelude::*;
use crate::*;
use super::syscall_new_process_share_pcid_spec::*;
use super::syscall_new_process_share_pcid_trace::*;

verus! {
/// Records the shared-PCID progress on the caller thread and ends the enter step.
pub(super) fn enter_new_process_share_pcid_commit(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, parent_ptr: RwLockProcessPtr,
    current_thrd_ptr: RwLockThreadPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, source_pagetable_ptr: RwLockPageTableRoot, endpoint: Option<RwLockEndpointPtr>,
    ep_idx: EndpointIdx, source_range: &VaRange4K, Tracked(current_thread_lock_perm): Tracked<&LockPerm>, Ghost(pcid): Ghost<Pcid>,
    Ghost(regs): Ghost<Registers>, Ghost(with_iommu): Ghost<bool>,
)
    requires
        old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() is Write,
        old(krnl).prc_mp.spec_index(parent_ptr).locking_thread() is Write,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread() is Write,
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, prc_mp: old(krnl).prc_mp,
            thrd_mp: old(krnl).thrd_mp, ep_mp: old(krnl).ep_mp, pt_mp: old(krnl).pt_mp, pt_lower: old(krnl).pt_lower, pcid_allc_mp: old(krnl).pcid_allc_mp, ..old(steps).snapshot_k() }),
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, parent_ptr),
        old(krnl).thrd_mp.unchanged_except(&old(steps).snapshot_k().thrd_mp, current_thrd_ptr),
        old(krnl).pt_mp.unchanged_except(&old(steps).snapshot_k().pt_mp, source_pagetable_ptr),
        old(krnl).pt_mp.spec_index(source_pagetable_ptr).lock_state_u() == old(steps).snapshot_k().pt_mp.spec_index(source_pagetable_ptr).lock_state_u().with_reader(cpu_id),
        old(krnl).pt_lower.view() =~= old(steps).snapshot_k().pt_lower.view().insert(source_pagetable_ptr, old(krnl).pt_lower.view().spec_index(source_pagetable_ptr)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).lower.pagetable_window_locks, *source_range, cpu_id),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        old(steps).snapshot_k().prc_mp.spec_index(parent_ptr).locking_thread() is None,
        old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).locking_thread() is None,
        endpoint is Some ==> old(steps).snapshot_k().ep_mp.spec_index(endpoint->Some_0).locking_thread() is None,
        match endpoint { Some(e) => old(krnl).ep_mp.unchanged_except(&old(steps).snapshot_k().ep_mp, e), None => old(krnl).ep_mp == old(steps).snapshot_k().ep_mp },
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(current_thrd_ptr),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(lctx).kernel_view_locking_state() is Acquire,
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        old(krnl).pcid_allc_mp.dom().contains(pcid_allc_ptr),
        old(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_container),
        old(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_container).view_rodata().view().pcid_allocator == pcid_allc_ptr,
        old(krnl).pcid_allc_mp == old(steps).snapshot_k().pcid_allc_mp,
        pcid == old(steps).snapshot_k().prc_mp.spec_index(parent_ptr).view_rodata().view().pcid,
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(krnl).prc_mp.dom().contains(parent_ptr),
        !old(krnl).prc_mp.spec_index(parent_ptr).view().zombie,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), parent_ptr, TypedLockMode::Write),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_proc == parent_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().proc_pagetable_ptr == source_pagetable_ptr,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None,
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == old(lctx).thread_id(),
        current_thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), source_pagetable_ptr, TypedLockMode::Read),
        endpoint is Some ==> {
            let ep_ptr = endpoint->Some_0;
            &&& edp_idx_valid(ep_idx)
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.wf()
            &&& old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().endpoint_descriptors.spec_index(ep_idx) == endpoint
            &&& old(krnl).ep_mp.dom().contains(ep_ptr)
            &&& typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), ep_ptr, TypedLockMode::Write)
        },
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k().inv(),
        {
            let cpu = old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).value;
            let thread = old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr);
            let process = old(steps).snapshot_k().prc_mp.spec_index(parent_ptr);
            let table = old(steps).snapshot_k().pt_mp.spec_index(source_pagetable_ptr);
            let base: usize = if with_iommu { 6 } else { 4 };
            &&& cpu.locking_thread() is None
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().current_thread == Some(current_thrd_ptr)
            &&& old(steps).snapshot_k().thrd_mp.dom().contains(current_thrd_ptr)
            &&& thread.locking_thread() is None
            &&& thread.view().syscall_progress.view() is None
            &&& !thread.being_killed()
            &&& thread.view().owning_proc == parent_ptr
            &&& thread.view().owning_container == old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_container
            &&& thread.view().quota_4k >= base + 3 * (*source_range).len
            &&& old(steps).snapshot_k().ctn_mp.dom().contains(old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_container)
            &&& old(steps).snapshot_k().ctn_mp.spec_index(old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_container).view_rodata().view().pcid_allocator == pcid_allc_ptr
            &&& old(steps).snapshot_k().prc_mp.dom().contains(parent_ptr)
            &&& process.locking_thread() is None
            &&& !process.being_killed()
            &&& !process.view().zombie
            &&& process.view().pagetable == source_pagetable_ptr
            &&& old(steps).snapshot_k().pt_mp.dom().contains(source_pagetable_ptr)
            &&& !(table.locking_thread() is Write)
            &&& table.view().higher.kernel_l4_end <= spec_v2l4index((*source_range).start)
            &&& forall|j: int| #![trigger (*source_range).view().spec_index(j)] 0 <= j < (*source_range).len ==> whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).mapping_4k().dom().contains((*source_range).view().spec_index(j))
                && whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index((*source_range).view().spec_index(j)).present
                && !whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).mapping_4k().spec_index((*source_range).view().spec_index(j)).is_io
            &&& (*source_range).wf()
            &&& 0 < (*source_range).len <= (usize::MAX - base) / 3
            &&& (if endpoint is Some { Some(ep_idx) } else { None }) is Some ==> edp_idx_valid((if endpoint is Some { Some(ep_idx) } else { None })->Some_0) && endpoint is Some && thread.view().endpoint_descriptors.spec_index((if endpoint is Some { Some(ep_idx) } else { None })->Some_0) == endpoint
            &&& endpoint is Some ==> old(steps).snapshot_k().ep_mp.dom().contains(endpoint->Some_0) && old(steps).snapshot_k().ep_mp.spec_index(endpoint->Some_0).locking_thread() is None
        },
        pagetable_range_windows_unlocked(whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).lower.pagetable_window_locks, (*source_range)),
    ensures
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() is Write,
        final(krnl).prc_mp.spec_index(parent_ptr).locking_thread() is Write,
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread() is Write,
        final(krnl).pt_mp.spec_index(source_pagetable_ptr).locking_thread() is Read,
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        final(steps).view().len() == old(steps).view().len() + 1,
        new_process_share_pcid_trace_after_enter(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id,
            *source_range, regs, if endpoint is Some { Some(ep_idx) } else { None }, with_iommu),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).snapshot_u() == kernel_k_to_kernel_u(*final(krnl)),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().ep_mp, final(krnl).ep_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl)),
        final(krnl).inv(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).page_lock_map() == old(lctx).page_lock_map(),
        final(lctx).cpu_lock_map() == old(lctx).cpu_lock_map(),
        final(lctx).pcid_needflush_lock_map() == old(lctx).pcid_needflush_lock_map(),
        final(lctx).cpu_offline_flag_lock_map() == old(lctx).cpu_offline_flag_lock_map(),
        final(lctx).container_lock_map() == old(lctx).container_lock_map(),
        final(lctx).process_lock_map() == old(lctx).process_lock_map(),
        final(lctx).thread_lock_map() == old(lctx).thread_lock_map(),
        final(lctx).endpoint_lock_map() == old(lctx).endpoint_lock_map(),
        final(lctx).scheduler_lock_map() == old(lctx).scheduler_lock_map(),
        final(lctx).pcid_counter_lock_map().dom().is_empty(),
        final(lctx).pcid_allocator_lock_map().dom().is_empty(),
        final(lctx).cpu_set_lock_map() == old(lctx).cpu_set_lock_map(),
        final(lctx).pagetable_lock_map() == old(lctx).pagetable_lock_map(),
        final(lctx).pagetable_window_lock_map() == old(lctx).pagetable_window_lock_map(),
        final(lctx).iommu_table_lock_map() == old(lctx).iommu_table_lock_map(),
        final(lctx).iommu_root_table_lock_map() == old(lctx).iommu_root_table_lock_map(),
        final(lctx).allocator_4k_lock_maps() == old(lctx).allocator_4k_lock_maps(),
        final(lctx).allocator_2m_lock_maps() == old(lctx).allocator_2m_lock_maps(),
        final(lctx).allocator_1g_lock_maps() == old(lctx).allocator_1g_lock_maps(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        final(krnl).ctn_mp.dom().contains(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_container),
        final(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_container).view_rodata() == old(krnl).ctn_mp.spec_index(old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().owning_container).view_rodata(),
        final(krnl).prc_mp.dom().contains(parent_ptr),
        final(krnl).prc_mp.spec_index(parent_ptr).view_lock() == old(krnl).prc_mp.spec_index(parent_ptr).view_lock(),
        final(krnl).prc_mp.spec_index(parent_ptr).is_init() == old(krnl).prc_mp.spec_index(parent_ptr).is_init(),
        final(krnl).prc_mp.spec_index(parent_ptr).view() == old(krnl).prc_mp.spec_index(parent_ptr).view(),
        final(krnl).prc_mp.spec_index(parent_ptr).view_rodata() == old(krnl).prc_mp.spec_index(parent_ptr).view_rodata(),
        final(krnl).prc_mp.spec_index(parent_ptr).locking_thread() == old(krnl).prc_mp.spec_index(parent_ptr).locking_thread(),
        final(krnl).prc_mp.spec_index(parent_ptr).control() == old(krnl).prc_mp.spec_index(parent_ptr).control(),
        final(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
            syscall_progress: Ghost(Some(SyscallProgress::NewProcess(NewProcessProgress {
                range: *source_range, regs, endpoint_index: if endpoint is Some { Some(ep_idx) } else { None }, with_iommu, pcid, child: None,
            }))),
            ..old(krnl).thrd_mp.spec_index(current_thrd_ptr).view()
        }),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        final(krnl).pt_mp.dom().contains(source_pagetable_ptr),
        held_pagetables_unchanged(old(krnl).pt_mp, final(krnl).pt_mp, old(lctx)),
        held_pagetable_windows_unchanged(old(krnl).pt_mp, old(krnl).pt_lower.view(), final(krnl).pt_mp, final(krnl).pt_lower.view(), old(lctx)),
        endpoint is Some ==> final(krnl).ep_mp.dom().contains(endpoint->Some_0) && final(krnl).ep_mp.spec_index(endpoint->Some_0) == old(krnl).ep_mp.spec_index(endpoint->Some_0),
{
    let ghost endpoint_index_opt: Option<EndpointIdx> = if endpoint is Some { Some(ep_idx) } else { None };
    proof {
        new_process_share_pcid_enter_step_pre_from_k(&old(steps).snapshot_k(), cpu_id, parent_ptr, current_thrd_ptr,
            old(steps).snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().owning_container, source_pagetable_ptr,
            endpoint, pcid_allc_ptr, *source_range, if endpoint is Some { Some(ep_idx) } else { None }, with_iommu);
    }
    let ghost entry_u = kernel_k_to_kernel_u(old(steps).snapshot_k());
    krnl.set_thread_syscall_progress(current_thrd_ptr, Ghost(Some(SyscallProgress::NewProcess(NewProcessProgress {
        range: *source_range, regs, endpoint_index: endpoint_index_opt, with_iommu, pcid, child: None,
    }))), Tracked(&*lctx), Tracked(current_thread_lock_perm));
    let ghost entered_k = *krnl;
    proof {
        let ghost unlocked_k = *krnl;
        assert(steps.snapshot_k().thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view() is None) by {
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
        };
        enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
        krnl.kernel_step_boundary_thread_syscall_progress_changed(&mut *lctx, &mut *steps, current_thrd_ptr);
        assert(new_process_share_pcid_trace_after_enter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), entry_u, cpu_id,
            *source_range, regs, endpoint_index_opt, with_iommu)) by {
            process_thread_wf_thread_at(old(krnl).prc_mp, old(krnl).thrd_mp, current_thrd_ptr); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
            kernel_cpu_process_thread_endpoint_wlocked_pagetable_rlocked_implies_u_step(&old(steps).snapshot_k(), old(krnl), old(lctx), cpu_id, parent_ptr, current_thrd_ptr, endpoint,
                None, None, None);
            kernel_thread_syscall_progress_changed_implies_u_step(old(krnl), &entered_k, current_thrd_ptr);
            new_process_share_pcid_enter_step_from_k(&old(steps).snapshot_k(), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(entered_k), cpu_id, parent_ptr, current_thrd_ptr, endpoint,
                *source_range, regs, endpoint_index_opt, with_iommu,
                whole_pagetable(old(steps).snapshot_k().pt_mp, old(steps).snapshot_k().pt_lower.view(), source_pagetable_ptr).lower.pagetable_window_locks,
                whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), source_pagetable_ptr).lower.pagetable_window_locks, pcid);
            new_process_share_pcid_trace_enter_step(&*steps, old(steps).view(), entry_u, kernel_k_to_kernel_u(unlocked_k), cpu_id, *source_range, regs, endpoint_index_opt, with_iommu);
        };
    }
}
} // verus!
