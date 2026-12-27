use vstd::prelude::*;
use crate::*;

verus! {
pub enum HaltCheckResult {
    /// The Idle cpu found its own shard empty and no offline request, and left its kernel step with its interrupt flag
    /// clear; the trap layer halts it next (`halt_until_interrupt`).
    Halt,
    /// The cpu's own shard holds a thread or its offline request bit is set: it left its step with its interrupt flag set,
    /// and its idle loop looks again.
    Continue,
    /// The attempt could not take the own cpu lock: the cpu carries a killer's mark.
    Refused,
}

/// The last kernel step of an idle-loop iteration in which every other step looked and found nothing: under its own
/// lock, its offline request cell and its own shard, the Idle cpu checks that its own shard is empty and its request
/// bit clear (`own_shard_empty_and_no_offline_request`); then it leaves its kernel step with its interrupt flag still
/// clear, so that the trap layer's `sti; hlt` follows with interrupts off since this step, and a wake-up sent by a
/// later section that gives it work stays pending and keeps the halt from happening. `Continue` when it found work,
/// `Refused` when a killer marked the cpu, without taking the lock. No outcome changes a kernel object or is a U step.
pub fn cpu_halt_check(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId) -> (ret: HaltCheckResult)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Idle,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() is Release,
        final(lctx).no_locks_held(),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(steps).snapshot_k() == *final(krnl),
        final(steps).view() == old(steps).view(),
        kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(*old(krnl)),
        (ret is Refused) == old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
        ret is Halt ==> final(krnl).cpu_op.view().view()[cpu_id as int] is Idle && !final(krnl).cpu_op.view().interrupts()[cpu_id as int].interrupts_on
            && !final(krnl).cpu_op.view().interrupts()[cpu_id as int].halted,
        forall|any_cpu_id: CpuId| #![trigger final(krnl).cpu_arr.spec_index(any_cpu_id)]
            index_valid(NUM_CPUS, any_cpu_id) ==> final(krnl).cpu_arr.spec_index(any_cpu_id).view().view().view() == old(krnl).cpu_arr.spec_index(any_cpu_id).view().view().view(),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    proof { steps.rebase_snapshot_k_if_unchanged(&*krnl); cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }
    let cpu_lock_res = krnl.wlock_own_cpu(cpu_id, Tracked(&mut *lctx));
    if cpu_lock_res.is_none() {
        proof { no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx); enter_kernel_view_release_preserving_lock_alignments(&*krnl, lctx); }
        return HaltCheckResult::Refused;
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    proof { cpu_op_wf_at(old(krnl).cpu_op.view().view(), old(krnl).cpu_arr, cpu_id); cpu_interrupt_state_wf_at(krnl.cpu_op.view(), cpu_id); }
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let ctn_ptr = cpu.owning_container();
    proof {
        assert(krnl.ctn_mp.dom().contains(ctn_ptr)) by { container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); };
        assert(krnl.ctn_mp.view().spec_index(ctn_ptr).is_init() && krnl.ctn_mp.view().spec_index(ctn_ptr).addr() == ctn_ptr) by { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); };
        assert({
            &&& krnl.cpu_offline_mp.dom().contains(cpu_offline_flags_ptr(ctn_ptr))
            &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ctn_ptr)).ctn_depth.view() == krnl.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth
        }) by { container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); container_cpu_offline_flags_wf_container_at(krnl.ctn_mp, krnl.cpu_offline_mp, ctn_ptr); };
        assert(page_ptr_2m_valid(ctn_ptr)) by { container_pages_wf_container_at(krnl.ctn_mp, krnl.pg_arr, ctn_ptr); };
    }
    let flags_ptr = ctn_ptr + 4096;
    let Tracked(flag_lock_perm) = krnl.wlock_cpu_offline_flag(flags_ptr, cpu_id, Tracked(&mut *lctx));
    let requested = krnl.cpu_offline_mp.read_flag(flags_ptr, cpu_id, Tracked(&flag_lock_perm));
    let sched_ptr = krnl.ctn_mp.borrow_rodata(ctn_ptr).borrow().sched_ptr;
    proof { container_scheduler_wf_container_at(krnl.ctn_mp, krnl.sched_mp, ctn_ptr); }
    let Tracked(shard_lock_perm) = krnl.wlock_scheduler_shard(sched_ptr, cpu_id, Tracked(&mut *lctx));
    proof {
        scheduler_objects_wf_implies_map_perms_wf(krnl.sched_mp); scheduler_objects_wf_at(krnl.sched_mp, sched_ptr);
        krnl.sched_mp.spec_index(sched_ptr).shard(cpu_id).queue.wf_implies_view_len_eq_len();
    }
    let empty = krnl.sched_mp.borrow_shard_typed(sched_ptr, cpu_id, Ghost(lctx.scheduler_lock_map()), Tracked(&*lctx), Tracked(&shard_lock_perm)).queue.len() == 0;
    proof {
        scheduler_shards_of_implies_shard_queue_at(krnl.sched_mp.spec_index(sched_ptr), cpu_id);
        assert(requested == cpu_offline_requests_of(krnl.cpu_offline_mp.spec_index(flags_ptr))[cpu_id as int]) by { reveal(cpu_offline_requests_of); };
    }
    krnl.wunlock_scheduler_shard(sched_ptr, cpu_id, Tracked(&mut *lctx), Tracked(shard_lock_perm));
    krnl.wunlock_cpu_offline_flag(flags_ptr, cpu_id, Tracked(&mut *lctx), Tracked(flag_lock_perm));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        if !requested && empty {
            own_cells_clear_implies_own_shard_empty_and_no_offline_request(*krnl, cpu_id, ctn_ptr);
        }
    }
    if !requested && empty {
        release_cpu_and_finish_syscall_for_halt(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Tracked(cpu_lock_perm));
        proof {
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(*old(krnl))) by {
                assert(krnl.cpu_op.view().view() =~= old(krnl).cpu_op.view().view()); kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
            };
        }
        HaltCheckResult::Halt
    } else {
        release_cpu_and_finish_syscall(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, Tracked(cpu_lock_perm));
        proof {
            assert(kernel_k_to_kernel_u(*krnl) == kernel_k_to_kernel_u(*old(krnl))) by {
                assert(krnl.cpu_op.view().view() =~= old(krnl).cpu_op.view().view()); kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(old(krnl), &*krnl);
            };
        }
        HaltCheckResult::Continue
    }
}
}
