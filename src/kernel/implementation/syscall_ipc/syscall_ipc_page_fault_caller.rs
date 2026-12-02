use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::{step_boundary_transitivity::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept, other_threads_holdings_kept};
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_trace::page_fault_caller_entry_result_from_k;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_spec::*;

verus! {
/// The locks and objects `lock_page_fault_caller` returns: the running thread and its process and page table, the recorded caller
/// and its process and page table, the three write locks, and the state `held_k` after the cpu and the running thread were locked.
pub struct PageFaultCallerLocked {
    pub process_ptr: RwLockProcessPtr, pub thread_ptr: RwLockThreadPtr, pub pagetable: RwLockPageTableRoot, pub caller_ptr: RwLockThreadPtr,
    pub caller_process_ptr: RwLockProcessPtr, pub caller_pagetable: RwLockPageTableRoot, pub cpu_lock_perm: Tracked<LockPerm>, pub thread_lock_perm: Tracked<LockPerm>,
    pub caller_lock_perm: Tracked<LockPerm>, pub held_k: Ghost<KernelK>,
}

/// Write-locks cpu `cpu_id`, its running thread, and the thread's recorded caller for the operations of a pager on the thread blocked
/// in a page fault on it, rejecting the cases of `page_fault_caller_entry_result` with every lock released, no step, and the reason
/// stated on the entry state; otherwise returns the three locks held and both processes and page tables.
pub(super) fn lock_page_fault_caller(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId)
    -> (ret: Result<PageFaultCallerLocked, RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).kernel_view_locking_state() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        other_threads_holdings_kept(*old(krnl), *final(krnl), old(lctx).thread_id()),
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ret is Err ==> ({
            let r = ret->Err_0;
            &&& Some(r) == page_fault_caller_entry_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id)
            &&& !(r is Success)
            &&& !(r is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(*old(krnl))
            &&& final(lctx).kernel_view_locking_state() is Release
            &&& final(lctx).no_locks_held()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view() == old(steps).view()
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            let held = e.held_k.view();
            let old_cpu = old(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu_lock = final(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu = cpu_lock.view().view();
            let thread = final(krnl).thrd_mp.spec_index(e.thread_ptr).view();
            let caller = final(krnl).thrd_mp.spec_index(e.caller_ptr).view();
            &&& *final(steps) == *old(steps)
            &&& final(lctx).kernel_view_locking_state() is Acquire
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom().is_empty()
            &&& final(lctx).process_lock_map().dom().is_empty()
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thread_ptr, e.caller_ptr]
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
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
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thread_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.caller_ptr, TypedLockMode::Write)
            &&& !old_cpu.locked()
            &&& cpu_lock.locking_thread() == (RwLockState::Write { thread_id: final(lctx).thread_id(), lock_id: e.cpu_lock_perm.view().lock_id() })
            &&& cpu == old_cpu.view().view() && cpu_lock.view().kernel_call_perm() is None
            &&& cpu_lock.being_killed() == old_cpu.being_killed() && cpu_lock.killer_info() == old_cpu.killer_info()
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& held == (KernelK { cpu_arr: held.cpu_arr, cpu_op: held.cpu_op, thrd_mp: held.thrd_mp, ..*old(krnl) })
            &&& held.cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& held.cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
            &&& held.thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.thread_ptr)
            &&& wlock_ensures(old(krnl).thrd_mp.spec_index(e.thread_ptr), held.thrd_mp.spec_index(e.thread_ptr), old(krnl).thrd_mp.lock_id_by_key(e.thread_ptr), final(lctx), e.thread_lock_perm.view())
            &&& *final(krnl) == (KernelK { thrd_mp: final(krnl).thrd_mp, ..held })
            &&& final(krnl).thrd_mp.unchanged_except(&held.thrd_mp, e.caller_ptr)
            &&& wlock_ensures(held.thrd_mp.spec_index(e.caller_ptr), final(krnl).thrd_mp.spec_index(e.caller_ptr), held.thrd_mp.lock_id_by_key(e.caller_ptr), final(lctx), e.caller_lock_perm.view())
            &&& held.thrd_mp.spec_index(e.caller_ptr) == old(krnl).thrd_mp.spec_index(e.caller_ptr)
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl))
            &&& cpu.state is Running && !cpu_lock.being_killed()
            &&& cpu.current_process == Some(e.process_ptr) && cpu.current_thread == Some(e.thread_ptr)
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& final(krnl).ctn_mp.dom().contains(thread.owning_container)
            &&& final(krnl).thrd_mp.dom().contains(e.thread_ptr) && !final(krnl).thrd_mp.spec_index(e.thread_ptr).being_killed()
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_proc == e.process_ptr && thread.proc_pagetable_ptr == e.pagetable
            &&& thread.caller == Some(e.caller_ptr)
            &&& thread.syscall_progress.view() is None && thread.free_quota_pending_clean() && thread.temp_alloc_clean() && !thread.exited.view()
            &&& final(krnl).thrd_mp.dom().contains(e.caller_ptr) && e.caller_ptr != e.thread_ptr && !final(krnl).thrd_mp.spec_index(e.caller_ptr).being_killed()
            &&& caller.state == (ThreadState::WAITING_REPLY { in_interrupt: true }) && caller.callee == Some(e.thread_ptr)
            &&& caller.owning_container == thread.owning_container && caller.owning_proc == e.caller_process_ptr && caller.proc_pagetable_ptr == e.caller_pagetable
            &&& caller.syscall_progress.view() is None && caller.free_quota_pending_clean() && caller.temp_alloc_clean() && !caller.exited.view()
            &&& e.caller_process_ptr != e.process_ptr
            &&& final(krnl).prc_mp.dom().contains(e.process_ptr) && !final(krnl).prc_mp.spec_index(e.process_ptr).view().zombie
            &&& final(krnl).prc_mp.spec_index(e.process_ptr).view().pagetable == e.pagetable
            &&& final(krnl).prc_mp.dom().contains(e.caller_process_ptr) && !final(krnl).prc_mp.spec_index(e.caller_process_ptr).view().zombie
            &&& final(krnl).prc_mp.spec_index(e.caller_process_ptr).view().pagetable == e.caller_pagetable
            &&& final(krnl).prc_mp.spec_index(e.caller_process_ptr).view_rodata().view().owning_container == thread.owning_container
            &&& e.pagetable != e.caller_pagetable
            &&& final(krnl).pt_mp.dom().contains(e.pagetable) && final(krnl).pt_mp.spec_index(e.pagetable).view().higher.proc_ptr == e.process_ptr
            &&& final(krnl).pt_mp.dom().contains(e.caller_pagetable) && final(krnl).pt_mp.spec_index(e.caller_pagetable).view().higher.proc_ptr == e.caller_process_ptr
        }),
{
    let locked = unmap_4k_lock_current_thread(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    let locked = match locked {
        Ok(locked) => locked,
        Err(r) => {
            proof { page_fault_caller_entry_result_from_k(&*old(krnl), cpu_id, Some(r)); }
            return Err(r);
        },
    };
    let process_ptr = locked.process_ptr;
    let thread_ptr = locked.thread_ptr;
    let Tracked(cpu_lock_perm) = locked.cpu_lock_perm;
    let Tracked(thread_lock_perm) = locked.thread_lock_perm;
    let ghost held_k = *krnl;
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), &*krnl)) by {
            broadcast use kernel_pagetable_nonlock_fields_unchanged_for_equal, kernel_iommu_table_nonlock_fields_unchanged_for_equal, kernel_process_nonlock_fields_unchanged_for_equal;
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
        };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        assert(kernel_endpoint_nonlock_fields_unchanged(old(krnl).ep_mp, krnl.ep_mp)) by { broadcast use kernel_endpoint_nonlock_fields_unchanged_for_equal; };
        thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thread_ptr); thread_caller_callee_wf_at(krnl.thrd_mp, thread_ptr);
    }
    let thread = krnl.thrd_mp.borrow_typed(thread_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
    let pagetable = thread.proc_pagetable_ptr;
    let caller_ptr = match thread.caller {
        Some(caller_ptr) => caller_ptr,
        None => {
            proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thread_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
            proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
            proof {
                assert_seqs_equal!(krnl.cpu_op.view().view(), old(krnl).cpu_op.view().view());
                kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
                page_fault_caller_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::ErrorNoPageFaultCaller));
            }
            return Err(RetValueType::ErrorNoPageFaultCaller);
        },
    };
    let caller_res = krnl.wlock_reply_waiting_caller_unless_killed(caller_ptr, Tracked(&mut *lctx));
    proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
    if caller_res.is_none() {
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thread_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
        proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        proof {
            assert_seqs_equal!(krnl.cpu_op.view().view(), old(krnl).cpu_op.view().view());
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
            page_fault_caller_entry_result_from_k(&*old(krnl), cpu_id, Some(RetValueType::ErrorIpcPeerKilled));
        }
        return Err(RetValueType::ErrorIpcPeerKilled);
    }
    let Tracked(caller_lock_perm) = caller_res.unwrap();
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    let caller_ref = krnl.thrd_mp.borrow_typed(caller_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&caller_lock_perm));
    let (caller_dangling, caller_in_interrupt) = match caller_ref.state {
        ThreadState::DANGLING => (true, false),
        ThreadState::WAITING_REPLY { in_interrupt } => (false, in_interrupt),
        _ => (false, false),
    };
    let caller_process_ptr = caller_ref.owning_proc;
    let caller_pagetable = caller_ref.proc_pagetable_ptr;
    if caller_dangling || !caller_in_interrupt || caller_process_ptr == process_ptr {
        let r = if caller_dangling { RetValueType::ErrorIpcCallerKilled } else if !caller_in_interrupt { RetValueType::ErrorNoPageFaultCaller } else { RetValueType::ErrorIpcSameProcess };
        krnl.wunlock_thread(caller_ptr, Tracked(&mut *lctx), Tracked(caller_lock_perm));
        proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        }
        proof { assert(other_threads_holdings_kept(steps.snapshot_k(), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        release_cpu_and_thread_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, thread_ptr, Tracked(thread_lock_perm), Tracked(cpu_lock_perm));
        proof { assert(other_threads_holdings_kept(*old(krnl), *krnl, old(lctx).thread_id())) by { broadcast use consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept; }; }
        proof {
            assert_seqs_equal!(krnl.cpu_op.view().view(), old(krnl).cpu_op.view().view());
            kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
            page_fault_caller_entry_result_from_k(&*old(krnl), cpu_id, Some(r));
        }
        return Err(r);
    }
    proof {
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, caller_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thread_ptr);
        process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, process_ptr); process_pagetable_wf_process_at(krnl.prc_mp, krnl.pt_mp, caller_process_ptr);
    }
    Ok(PageFaultCallerLocked {
        process_ptr, thread_ptr, pagetable, caller_ptr, caller_process_ptr, caller_pagetable, cpu_lock_perm: Tracked(cpu_lock_perm), thread_lock_perm: Tracked(thread_lock_perm),
        caller_lock_perm: Tracked(caller_lock_perm), held_k: Ghost(held_k),
    })
}
} // verus!
