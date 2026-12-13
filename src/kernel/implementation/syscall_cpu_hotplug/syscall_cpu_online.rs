use vstd::prelude::*;
use crate::*;
use super::syscall_cpu_hotplug_spec::*;
use super::syscall_cpu_hotplug_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_cpu_online_child_eof::{cpu_online_child_eof, cpu_online_child_eof_transition_framing};

verus! {
/// Brings `target_cpu_id`, an Off cpu of the caller's container, back to Idle under the cpu, cpu-set, and Off-cpu locks and wakes
/// it with an IPI while still holding it. Any request bit of an Off cpu is already clear.
pub fn syscall_cpu_online(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, target_cpu_id: CpuId) -> (ret: RetValueType)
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
        cpu_online_syscall_trace(final(steps).view().subrange(old(steps).view().len() as int, final(steps).view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*final(krnl)), cpu_id, target_cpu_id, ret),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret == cpu_online_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    if target_cpu_id >= NUM_CPUS {
        proof {
            enter_kernel_view_release_preserving_lock_alignments(&*krnl, &mut *lctx);
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
            cpu_online_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id, RetValueType::ErrorCpuOwnerMismatch);
        }
        return RetValueType::ErrorCpuOwnerMismatch;
    }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        proof {
            cpu_online_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id, RetValueType::CpuIdle);
            cpu_online_result_from_k(&*old(krnl), cpu_id, target_cpu_id, RetValueType::CpuIdle);
        }
        return RetValueType::CpuIdle;
    }
    let Tracked(cpu_lock_perm) = cpu_lock_res.unwrap();
    proof { assert(krnl.ctn_mp.dom().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container)) by { container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); }; }
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_lock_perm));
    let ctn_ptr = cpu.owning_container();
    proof { assert(krnl.ctn_mp.view().spec_index(ctn_ptr).is_init() && krnl.ctn_mp.view().spec_index(ctn_ptr).addr() == ctn_ptr) by { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); }; }
    let container_ro = krnl.ctn_mp.borrow_rodata(ctn_ptr);
    let cpu_set_ptr = container_ro.borrow().cpu_set;
    proof { assert(krnl.cpu_set_mp.dom().contains(cpu_set_ptr) && krnl.cpu_set_mp.spec_index(cpu_set_ptr).inv()) by { container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, ctn_ptr); cpu_set_objects_wf_at(krnl.cpu_set_mp, cpu_set_ptr); }; }
    proof {
        // The running caller's process lives in the container, so its cpu set is not marked.
        assert(!krnl.cpu_set_mp.spec_index(cpu_set_ptr).being_killed()) by {
            thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
            container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, ctn_ptr); cpu_set_kill_mark_wf_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, cpu_set_ptr);
        };
    }
    let Tracked(cpu_set_lock_perm) = krnl.wlock_cpu_set(cpu_set_ptr, Tracked(lctx));
    let cpu_set = krnl.cpu_set_mp.borrow_typed(cpu_set_ptr, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&cpu_set_lock_perm));
    let result = if !cpu_set.owned_cpus.contains(target_cpu_id) { RetValueType::ErrorCpuOwnerMismatch }
        else if !cpu_set.owned_cpus.is_off(target_cpu_id) { RetValueType::ErrorCpuNotOff }
        else { RetValueType::Success };
    proof {
        assert(result == cpu_online_syscall_result(kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id)) by {
            container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, ctn_ptr, target_cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, target_cpu_id);
            cpu_online_result_from_k(&*old(krnl), cpu_id, target_cpu_id, result);
        };
    }
    let success = if let RetValueType::Success = result { true } else { false };
    if !success {
        krnl.wunlock_cpu_set(cpu_set_ptr, Tracked(lctx), Tracked(cpu_set_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            steps.end_kernel_step_unchanged(&*krnl, &*lctx);
            cpu_online_trace_stutter(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), cpu_id, target_cpu_id, result);
        }
        return result;
    }
    proof {
        assert({
            &&& krnl.cpu_arr.spec_index(target_cpu_id).view().view().view().state is Off
            &&& krnl.cpu_arr.spec_index(target_cpu_id).view().view().view().owning_container == ctn_ptr
            &&& target_cpu_id != cpu_id
            &&& !lctx.cpu_lock_map().dom().contains(target_cpu_id)
        }) by { container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, ctn_ptr, target_cpu_id); cpu_array_wf_at(krnl.cpu_arr, krnl.dflt_pt.view(), target_cpu_id); };
    }
    let Tracked(target_lock_perm) = krnl.wlock_off_cpu(target_cpu_id, cpu_set_ptr, Tracked(lctx));
    proof { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, target_cpu_id); }
    let ghost old_target_lock_id = krnl.cpu_arr.lock_id_by_index(target_cpu_id);
    let ghost online_pre = *krnl;
    {
        let cpu_set_mut = krnl.cpu_set_mp.borrow_mut_typed(cpu_set_ptr, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&cpu_set_lock_perm));
        cpu_set_mut.owned_cpus.mark_on(target_cpu_id);
        let target_cpu = krnl.cpu_arr.borrow_mut_typed(target_cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&target_lock_perm));
        target_cpu.publish_idle_from_off();
    }
    proof { lctx.enter_kernel_view_release(); lctx.update_lock_id(KernelObjId::Cpu(target_cpu_id), old_target_lock_id, krnl.cpu_arr.lock_id_by_index(target_cpu_id)); }
    krnl.cpu_arr.wake_remote(target_cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(&*lctx), Tracked(&target_lock_perm));
    proof {
        assert(cpu_online_child_eof_transition_framing(online_pre, *krnl, cpu_set_ptr, target_cpu_id, ctn_ptr)) by { reveal(cpu_online_child_eof_transition_framing); };
        cpu_online_child_eof(online_pre, *krnl, cpu_set_ptr, target_cpu_id, ctn_ptr);
    }
    krnl.wunlock_cpu(target_cpu_id, Tracked(lctx), Tracked(target_lock_perm));
    krnl.wunlock_cpu_set(cpu_set_ptr, Tracked(lctx), Tracked(cpu_set_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
    proof {
        let ghost online_before = steps.view();
        assert(krnl.cpu_op.view().view() =~= steps.snapshot_k().cpu_op.view().view().update(target_cpu_id as int, CpuOpState::Idle));
        assert(kernel_cpu_online_changed(&steps.snapshot_k(), &*krnl, cpu_id, ctn_ptr, target_cpu_id)) by { reveal(kernel_cpu_online_changed); };
        steps.end_kernel_step_cpu_online_changed(&*krnl, &*lctx, cpu_id, ctn_ptr, target_cpu_id);
        assert({
            &&& cpu_online_syscall_trace(steps.view().subrange(old(steps).view().len() as int, steps.view().len() as int), kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id, RetValueType::Success)
        }) by {
            cpu_online_step_from_u(kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, ctn_ptr, target_cpu_id);
            cpu_online_trace_step(&*steps, online_before, kernel_k_to_kernel_u(*old(krnl)), kernel_k_to_kernel_u(*krnl), cpu_id, target_cpu_id);
        };
    }
    RetValueType::Success
}
}
