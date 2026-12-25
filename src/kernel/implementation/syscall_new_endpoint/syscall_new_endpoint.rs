use vstd::prelude::*;
use crate::*;
use super::syscall_new_endpoint_spec::*;
use super::syscall_new_endpoint_trace::*;
use super::syscall_new_endpoint_helpers::commit_new_endpoint;

verus! {
/// Create an empty receive endpoint of the running thread's container at the caller's empty
/// descriptor `edp_idx`, funded by one 4K quota of the caller. The first section locks the cpu and the container and ends
/// with the container lock step. Success then records an entering step that write-locks the process and the thread, a
/// finishing step that publishes the endpoint and unlocks those two, and the release step of the container and the cpu; a
/// rejection after the container lock records the release step. The result is `new_endpoint_syscall_result` of the state at
/// entry and of the state the second section starts from.
pub fn syscall_new_endpoint(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, edp_idx: EndpointIdx) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        edp_idx_valid(edp_idx),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view().spec_index(cpu_id as int) is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(steps).snapshot_k() == *old(krnl),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        new_endpoint_syscall_spec(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)),
            final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), cpu_id, edp_idx, ret),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            new_endpoint_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, RetValueType::CpuIdle);
            new_endpoint_result_from_k(&*old(krnl), &*old(krnl), cpu_id, edp_idx, RetValueType::CpuIdle);
        }
        return RetValueType::CpuIdle;
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
        &&& krnl.ctn_mp.dom().contains(cpu.owning_ctn)
        &&& cpu.current_prc is Some
        &&& cpu.current_thrd is Some
        &&& krnl.prc_mp.dom().contains(cpu.current_prc.unwrap())
        &&& krnl.thrd_mp.dom().contains(cpu.current_thrd.unwrap())
        &&& krnl.ctn_mp.spec_index(cpu.owning_ctn).view_rodata().view().depth == cpu.ctn_depth
        &&& krnl.prc_mp.spec_index(cpu.current_prc.unwrap()).view_rodata().view().depth == cpu.prc_depth
    }) by {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
    };
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let prc_ptr = cpu.current_process().unwrap();
    let thrd_ptr = cpu.current_thread().unwrap();
    let ctn_ptr = cpu.owning_container();
    let requested = LockOwnerId::Some(cpu.process_depth());
    let container_res = wlock_own_container_and_end_step(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, requested);
    let Tracked(container_lock_perm) = match container_res {
        DynamicWLockResult::Acquired(perm) => perm,
        DynamicWLockResult::Killed(_) => {
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(ctn_ptr), None, None, None, None, None);
                new_endpoint_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int),
                    kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, RetValueType::ErrorContainerKilled);
                new_endpoint_result_from_k(&*old(krnl), &*old(krnl), cpu_id, edp_idx, RetValueType::ErrorContainerKilled);
            }
            return RetValueType::ErrorContainerKilled;
        },
        DynamicWLockResult::DepthConflict { .. } => {
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(ctn_ptr), None, None, None, None, None);
                new_endpoint_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int),
                    kernel_k_to_kernel_u(*old(krnl)), cpu_id, edp_idx, RetValueType::ErrorContainerLockOrderConflict);
                new_endpoint_result_from_k(&*old(krnl), &*old(krnl), cpu_id, edp_idx, RetValueType::ErrorContainerLockOrderConflict);
            }
            return RetValueType::ErrorContainerLockOrderConflict;
        },
    };
    let ghost mid = *krnl;
    let ghost locked_steps = steps.view();
    assert({
        &&& krnl.prc_mp.dom().contains(prc_ptr)
        &&& krnl.thrd_mp.dom().contains(thrd_ptr)
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr
        &&& krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
        &&& !krnl.prc_mp.spec_index(prc_ptr).view().zombie
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().ctn_depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().prc_depth
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().prc_depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().prc_depth
    }) by {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
        container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
        process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, prc_ptr, thrd_ptr);
    };
    let container = krnl.ctn_mp.borrow_typed(ctn_ptr, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(&container_lock_perm));
    if container.zombie {
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
            new_endpoint_trace_release(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), locked_steps.last().new_u,
                kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, RetValueType::ErrorContainerZombie);
            new_endpoint_result_from_k(&*old(krnl), &mid, cpu_id, edp_idx, RetValueType::ErrorContainerZombie);
        }
        return RetValueType::ErrorContainerZombie;
    }
    let process_res = krnl.wlock_process_unless_killed(prc_ptr, Ghost(cpu_id), Tracked(&mut *lctx));
    if process_res.is_none() {
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
            new_endpoint_trace_release(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), locked_steps.last().new_u,
                kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, RetValueType::ErrorProcessKilled);
            new_endpoint_result_from_k(&*old(krnl), &mid, cpu_id, edp_idx, RetValueType::ErrorProcessKilled);
        }
        return RetValueType::ErrorProcessKilled;
    }
    let Tracked(process_lock_perm) = process_res.unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
            new_endpoint_trace_release(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)), locked_steps.last().new_u,
                kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, RetValueType::ErrorThreadKilled);
            new_endpoint_result_from_k(&*old(krnl), &mid, cpu_id, edp_idx, RetValueType::ErrorThreadKilled);
        }
        return RetValueType::ErrorThreadKilled;
    }
    let Tracked(thread_lock_perm) = thread_res.unwrap();
    let thread_ref = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(&thread_lock_perm));
    let target_in_use = thread_ref.edp_descriptors.get(edp_idx).is_some();
    let no_quota = thread_ref.quota_4k == 0;
    if target_in_use || no_quota {
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            let ret = if target_in_use { RetValueType::ErrorIpcEndpointTargetInUse } else { RetValueType::ErrorNoQuota };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
            new_endpoint_trace_release(&*steps, old(steps).view(), kernel_k_to_kernel_u(*old(krnl)),
                locked_steps.last().new_u, kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, edp_idx, ret);
            new_endpoint_result_from_k(&*old(krnl), &mid, cpu_id, edp_idx, ret);
        }
        if target_in_use { return RetValueType::ErrorIpcEndpointTargetInUse; }
        return RetValueType::ErrorNoQuota;
    }
    proof {
        new_endpoint_result_from_k(&*old(krnl), &mid, cpu_id, edp_idx, RetValueType::Success);
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    commit_new_endpoint(
        krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, prc_ptr, thrd_ptr, edp_idx,
        Tracked(container_lock_perm), Tracked(process_lock_perm), Tracked(thread_lock_perm), Tracked(cpu_lock_perm),
        Ghost(old(steps).view().len() as int), Ghost(kernel_k_to_kernel_u(*old(krnl))),
    );
    RetValueType::Success
}
}
