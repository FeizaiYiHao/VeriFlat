use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept, kernel_invariant_implies_other_threads_holdings_kept_reflexive};
use super::syscall_thread_exit_spec::*;
use super::syscall_thread_exit_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_zombie_spec::thread_exit_running_to_zombie_eof_transition_framing;
#[cfg(verus_keep_ghost)]
use super::syscall_thread_exit_zombie_eof::{thread_exit_running_to_zombie_eof, thread_exit_running_to_zombie_eof_fields};

verus! {
/// A refused exit of the running thread `thrd_ptr` of `prc_ptr` in `ctn_ptr` on the write-held cpu `cpu_id`: a killer marked the container
/// of a root process (`root`) or the process otherwise. A thread its killer has already marked stays on its cpu and the call returns
/// ErrorThreadKilled with no step; any other thread becomes a zombie, the cpu goes idle on the default page table in one recorded step,
/// and the call returns ErrorContainerKilled for a root process, else ErrorProcessKilled.
pub(super) fn thread_exit_running_to_zombie(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, Ghost(ctn_ptr): Ghost<RwLockContainerPtr>,
    Ghost(prc_ptr): Ghost<RwLockProcessPtr>, thrd_ptr: RwLockThreadPtr, root: bool, Tracked(cpu_lock_perm): Tracked<LockPerm>, Ghost(bound): Ghost<nat>,
) -> (ret: RetValueType)
    requires
        other_threads_holdings_kept(old(steps).snapshot_k(), *old(krnl), old(lctx).thread_id()),
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        1 <= bound,
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom().is_empty(),
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        cpu_lock_perm.state() is WriteLock && cpu_lock_perm.thread_id() == old(lctx).thread_id(),
        cpu_lock_perm.lock_id() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
        *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ctn_mp: old(krnl).ctn_mp, prc_mp: old(krnl).prc_mp, ..old(steps).snapshot_k() }),
        old(krnl).ctn_mp.unchanged_except(&old(steps).snapshot_k().ctn_mp, ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr) == old(steps).snapshot_k().ctn_mp.spec_index(ctn_ptr),
        old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, prc_ptr),
        old(krnl).prc_mp.spec_index(prc_ptr) == old(steps).snapshot_k().prc_mp.spec_index(prc_ptr),
        root ==> old(krnl).prc_mp == old(steps).snapshot_k().prc_mp,
        !root ==> old(krnl).ctn_mp == old(steps).snapshot_k().ctn_mp,
        old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
        old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
        old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locking_thread() is None,
        thread_cpu_wf(old(steps).snapshot_k().thrd_mp, old(steps).snapshot_k().cpu_arr),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
        kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().ep_mp, old(krnl).ep_mp),
        !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
        old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view()
            == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running,
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_container == ctn_ptr,
        old(krnl).ctn_mp.dom().contains(ctn_ptr) && old(krnl).prc_mp.dom().contains(prc_ptr) && old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr && old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_container == ctn_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().container_depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().container_depth,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().process_depth == old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().process_depth,
        root == (old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == 0),
        old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth == old(krnl).thrd_mp.spec_index(thrd_ptr).view().process_depth,
        if root { old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed() } else { old(krnl).prc_mp.spec_index(prc_ptr).being_killed() },
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).kernel_view_locking_state() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        ret == thread_exit_syscall_result(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
        !(ret is CpuIdle),
        thread_exit_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(old(steps).snapshot_k()),
            kernel_k_to_kernel_u(*final(krnl)), cpu_id, bound),
{
    let ghost snap = steps.snapshot_k();
    let ghost entry = *krnl;
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, if root { Some(ctn_ptr) } else { None }, if root { None } else { Some(prc_ptr) }, Some(thrd_ptr), None, None, None);
            thread_exit_syscall_result_from_k(&snap, cpu_id, RetValueType::ErrorThreadKilled);
            thread_exit_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), &snap, cpu_id, bound);
        }
        return RetValueType::ErrorThreadKilled;
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    let Tracked(needflush_perm) = krnl.wlock_pcid_needflush(cpu_id, KERNEL_DEFAULT_PCID, Tracked(&mut *lctx));
    let ghost locked_k = *krnl;
    let ghost old_thread_lock_id = krnl.thrd_mp.lock_id_by_key(thrd_ptr);
    proof {
        assert(krnl.cpu_arr.inv() && krnl.cpu_arr.spec_index(cpu_id).view().is_init() && krnl.cpu_arr.spec_index(cpu_id).view().view().wf()) by {
            cpu_array_wf_implies_array_inv(krnl.cpu_arr, krnl.dflt_pt.view()); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), cpu_id);
        };
        cpu_trap_frame_wf_at(krnl.cpu_trap_frame.view().view(), krnl.cpu_arr, cpu_id); thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); thread_perms_wf_at(krnl.thrd_mp, thrd_ptr);
        thread_perms_wf_implies_node_slot_addrs(krnl.thrd_mp, thrd_ptr);
    }
    let tracked frame = krnl.cpu_trap_frame.borrow_mut().take(&*lctx);
    {
        let thread = krnl.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
        thread.running_to_zombie(Tracked(frame));
    }
    let ghost old_cpu_lock_id = krnl.cpu_arr.lock_id_by_index(cpu_id);
    let default_cr3 = krnl.dflt_pt.borrow().cr3;
    assert(page_ptr_valid(default_cr3)) by { old(krnl).default_pagetable_wf_implies_view_inv(); old(krnl).dflt_pt.view().table_pages_wf_cr3_at(); };
    krnl.cpu_arr.block_current(cpu_id, default_cr3, &mut krnl.cpu_tlb, &mut krnl.pcid_needflush, &mut krnl.cpu_hw_cr3_pcid, Ghost(krnl.cpu_op.view().view()),
        Tracked(&needflush_perm), Tracked(&mut *lctx), Tracked(&cpu_lock_perm));
    let ghost flushed = locked_k.pcid_needflush.spec_index(cpu_id, KERNEL_DEFAULT_PCID).view().needflush;
    proof {
        lctx.update_lock_id(KernelObjId::Thread(thrd_ptr), old_thread_lock_id, krnl.thrd_mp.lock_id_by_key(thrd_ptr));
        lctx.update_lock_id(KernelObjId::Cpu(cpu_id), old_cpu_lock_id, krnl.cpu_arr.lock_id_by_index(cpu_id));
        assert(thread_exit_running_to_zombie_eof_transition_framing(locked_k, *krnl, cpu_id, thrd_ptr)) by { reveal(thread_exit_running_to_zombie_eof_transition_framing); };
        thread_exit_running_to_zombie_eof(locked_k, *krnl, cpu_id, ctn_ptr, prc_ptr, thrd_ptr);
        assert(other_threads_holdings_kept(locked_k, *krnl, old(lctx).thread_id())) by {
            kernel_invariant_implies_other_threads_holdings_kept_reflexive(locked_k, old(lctx).thread_id());
            reveal(thread_exit_running_to_zombie_eof_transition_framing); reveal(other_threads_holdings_kept);
        };
    }
    let ghost mid = *krnl;
    krnl.wunlock_pcid_needflush(cpu_id, KERNEL_DEFAULT_PCID, Tracked(&mut *lctx), Tracked(needflush_perm));
    krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
    proof {
        thread_exit_running_to_zombie_eof_fields(snap, entry, locked_k, mid, *krnl, cpu_id, thrd_ptr);
        assert(kernel_thread_state_changed(&snap, &*krnl, thrd_ptr)) by { reveal(kernel_thread_state_changed); };
        assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; };
        steps.end_kernel_step_thread_state_changed(&*krnl, &*lctx, thrd_ptr, ThreadState::RUNNING { cpu_id }, ThreadState::ZOMBIE);
        thread_exit_zombie_step_pre_from_k(&snap, cpu_id, ctn_ptr, prc_ptr, thrd_ptr);
        kernel_running_thread_to_zombie_implies_u_step(&snap, &*krnl, cpu_id, thrd_ptr, flushed);
        thread_exit_zombie_step_from_u(kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(*krnl), cpu_id, thrd_ptr, flushed);
        thread_exit_trace_zombie_step(&*steps, old(steps).view(), kernel_k_to_kernel_u(snap), kernel_k_to_kernel_u(*krnl), cpu_id, bound);
        thread_exit_syscall_result_from_k(&snap, cpu_id, if root { RetValueType::ErrorContainerKilled } else { RetValueType::ErrorProcessKilled });
        no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx);
    }
    if root { RetValueType::ErrorContainerKilled } else { RetValueType::ErrorProcessKilled }
}
} // verus!
