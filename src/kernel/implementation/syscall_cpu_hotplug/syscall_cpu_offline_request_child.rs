use vstd::prelude::*;
use crate::*;
use super::syscall_cpu_hotplug_spec::*;
use super::syscall_cpu_hotplug_trace::*;
use super::syscall_cpu_offline_request_child_locked::cpu_offline_request_child_locked;

verus! {
/// Asks `target_cpu_id`, a cpu of the `child_idx`-th child of the caller's live, non-zombie container, to go Off at its next schedule
/// check: under the cpu, the caller's container, the child's request cell, and the child's cpu-set lock, the
/// child's table records the request. The target notices the request on its next pass through its idle loop or schedule
/// check.
pub fn syscall_cpu_offline_request_child(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        cpu_offline_request_child_syscall_spec(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)),
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, child_idx, target_cpu_id, ret),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if target_cpu_id >= NUM_CPUS {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
            cpu_offline_request_child_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id, RetValueType::ErrorCpuOwnerMismatch);
        }
        return RetValueType::ErrorCpuOwnerMismatch;
    }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            cpu_offline_request_child_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id, RetValueType::CpuIdle);
            cpu_offline_request_child_result_from_k(&*old(krnl), &*old(krnl), cpu_id, child_idx, target_cpu_id, RetValueType::CpuIdle, false);
        }
        return RetValueType::CpuIdle;
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
        &&& krnl.ctn_mp.dom().contains(cpu.owning_ctn)
        &&& cpu.current_prc is Some
        &&& krnl.prc_mp.dom().contains(cpu.current_prc.unwrap())
        &&& krnl.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().depth == cpu.ctn_depth
        &&& krnl.prc_mp.spec_index(cpu.current_prc.unwrap()).view_rodata().view().depth == cpu.prc_depth
    }) by {
        container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
    };
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let caller_ptr = cpu.owning_container();
    let requested = LockOwnerId::Some(cpu.process_depth());
    let container_res = wlock_own_container_and_end_step(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, caller_ptr, requested);
    let Tracked(container_lock_perm) = match container_res {
        DynamicWLockResult::Acquired(perm) => perm,
        DynamicWLockResult::Killed(_) => {
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(caller_ptr), None, None, None, None, None);
                cpu_offline_request_child_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id, RetValueType::ErrorContainerKilled);
                cpu_offline_request_child_result_from_k(&*old(krnl), &*old(krnl), cpu_id, child_idx, target_cpu_id, RetValueType::ErrorContainerKilled, false);
            }
            return RetValueType::ErrorContainerKilled;
        },
        DynamicWLockResult::DepthConflict { .. } => {
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(caller_ptr), None, None, None, None, None);
                cpu_offline_request_child_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id, RetValueType::ErrorContainerLockOrderConflict);
                cpu_offline_request_child_result_from_k(&*old(krnl), &*old(krnl), cpu_id, child_idx, target_cpu_id, RetValueType::ErrorContainerLockOrderConflict, false);
            }
            return RetValueType::ErrorContainerLockOrderConflict;
        },
    };
    let ghost mid = *krnl;
    let ghost locked_steps = steps.view();
    proof {
        let prc_ptr = krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_prc.unwrap();
        assert({
            &&& krnl.prc_mp.dom().contains(prc_ptr)
            &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().prc_depth
            &&& krnl.ctn_mp.spec_index(caller_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)
            &&& krnl.ctn_mp.spec_index(caller_ptr).inv()
        }) by {
            process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); container_objects_wf_at(krnl.ctn_mp, caller_ptr);
        };
    }
    let caller = krnl.ctn_mp.borrow_typed(caller_ptr, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(&container_lock_perm));
    if caller.zombie {
        krnl.wunlock_container(caller_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, caller_ptr);
            cpu_offline_request_child_trace_steps(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), locked_steps.last().new_u,
                kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id, RetValueType::ErrorContainerZombie);
            cpu_offline_request_child_result_from_k(&*old(krnl), &mid, cpu_id, child_idx, target_cpu_id, RetValueType::ErrorContainerZombie, false);
        }
        return RetValueType::ErrorContainerZombie;
    }
    proof { caller.children.wf_implies_view_len_eq_len(); }
    if child_idx >= caller.children.len() {
        krnl.wunlock_container(caller_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, caller_ptr);
            cpu_offline_request_child_trace_steps(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), locked_steps.last().new_u,
                kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id, RetValueType::ErrorCpuOwnerMismatch);
            cpu_offline_request_child_result_from_k(&*old(krnl), &mid, cpu_id, child_idx, target_cpu_id, RetValueType::ErrorCpuOwnerMismatch, false);
        }
        return RetValueType::ErrorCpuOwnerMismatch;
    }
    let ret = cpu_offline_request_child_locked(krnl, Tracked(lctx), Tracked(steps), cpu_id, child_idx,
        target_cpu_id, caller_ptr, Tracked(cpu_lock_perm), Tracked(container_lock_perm), Ghost(*old(krnl)));
    proof {
        cpu_offline_request_child_trace_steps(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)),
            locked_steps.last().new_u, kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id, ret);
    }
    ret
}
}
