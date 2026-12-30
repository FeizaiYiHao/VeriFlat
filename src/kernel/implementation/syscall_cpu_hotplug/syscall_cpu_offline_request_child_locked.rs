// Module group: `syscall_cpu_offline_request_child_locked`, `syscall_cpu_online_child_locked`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use super::syscall_cpu_hotplug_spec::*;
use super::syscall_cpu_hotplug_trace::*;
#[cfg(verus_keep_ghost)]
use super::syscall_cpu_offline_request_eof::{cpu_offline_request_eof, cpu_offline_request_eof_transition_framing};
#[cfg(verus_keep_ghost)]
use super::syscall_cpu_online_child_eof::{cpu_online_child_eof, cpu_online_child_eof_transition_framing};

// ---- syscall_cpu_offline_request_child_locked.rs ----
verus! {
/// With `cpu_id` and the caller's live, non-zombie container `caller_ptr` write-held since the container lock step, at the start
/// of the call's second section, asks `target_cpu_id`, a cpu of the `child_idx`-th child, to go Off under the child's request cell
/// and cpu-set locks and releases every lock, the container first; the target notices the request on its next pass through its
/// idle loop or schedule check. `entry` is the call's entry state.
pub(super) fn cpu_offline_request_child_locked(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId,
    caller_ptr: RwLockContainerPtr, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(container_lock_perm): Tracked<LockPerm>, Ghost(entry): Ghost<KernelK>,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, target_cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).ctn_mp.perms_wf(),
        !old(krnl).ctn_mp.spec_index(caller_ptr).view_ghost().owned_prcs.view().is_empty(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        ({
            let cpu_lock = old(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu = cpu_lock.view().view();
            &&& cpu_lock.locking_thread() == RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }
            &&& cpu_lock_perm.state() is WriteLock
            &&& cpu_lock_perm.thread_id() == old(lctx).thread_id()
            &&& cpu.state is Running
            &&& !cpu_lock.being_killed()
            &&& cpu.owning_ctn == caller_ptr
            &&& cpu.current_prc is Some
            &&& old(krnl).prc_mp.dom().contains(cpu.current_prc->Some_0)
        }),
        ({
            let c = old(krnl).ctn_mp.spec_index(caller_ptr);
            let prc_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc->Some_0;
            &&& old(krnl).ctn_mp.dom().contains(caller_ptr)
            &&& c.locking_thread() == RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: container_lock_perm.token() }
            &&& c.inv()
            &&& !c.being_killed()
            &&& !c.view().zombie
            &&& c.write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth))
            &&& container_lock_perm.state() is WriteLock
            &&& container_lock_perm.thread_id() == old(lctx).thread_id()
            &&& child_idx < c.view().children.view().len()
        }),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), caller_ptr, TypedLockMode::Write),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= set![caller_ptr],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        cpu_array_wf(entry.cpu_arr, entry.dflt_pt.view()),
        process_cpu_wf(entry.prc_mp, entry.cpu_arr),
        ({
            let cpu = entry.cpu_arr.spec_index(cpu_id).view();
            let caller = entry.ctn_mp.spec_index(caller_ptr);
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().owning_ctn == caller_ptr
            &&& entry.ctn_mp.dom().contains(caller_ptr)
            &&& !caller.being_killed()
            &&& !(caller.write_owner_u() is Some && caller.write_owner_u()->Some_0 < LockOwnerId::Some(cpu.view().view().prc_depth))
        }),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        !(ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict),
        ret is Success && !cpu_offline_request_child_pending(kernel_k_to_kernel_u(old(steps).snapshot_k()), target_cpu_id)
            ==> cpu_offline_request_child_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, target_cpu_id)
            && cpu_offline_request_child_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, target_cpu_id),
        !(ret is Success && !cpu_offline_request_child_pending(kernel_k_to_kernel_u(old(steps).snapshot_k()), target_cpu_id))
            ==> container_release_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id)
            && container_release_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret == cpu_offline_request_child_syscall_result(kernel_k_to_kernel_u(entry), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, child_idx, target_cpu_id),
{
    let ghost mid = steps.snapshot_k();
    let caller = krnl.ctn_mp.borrow_typed(caller_ptr, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(&container_lock_perm));
    proof { caller.children.wf_implies_view_len_eq_len(); }
    let child_ptr = caller.children.get(child_idx);
    proof {
        assert({
            &&& krnl.ctn_mp.dom().contains(child_ptr)
            &&& krnl.ctn_mp.spec_index(child_ptr).view_rodata().view().parent == Some(caller_ptr)
            &&& child_ptr != caller_ptr
            &&& krnl.ctn_mp.spec_index(child_ptr).view_rodata().view().depth == krnl.ctn_mp.spec_index(caller_ptr).view_rodata().view().depth + 1
            &&& krnl.ctn_mp.spec_index(caller_ptr).view_rodata().view().depth == krnl.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth
        }) by {
            container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); container_children_parent_wf_at(krnl.rt_ctn, krnl.ctn_mp, caller_ptr, child_ptr);
            container_root_wf_at(krnl.rt_ctn, krnl.ctn_mp, child_ptr); container_root_wf_at(krnl.rt_ctn, krnl.ctn_mp, krnl.rt_ctn);
        };
        assert(page_ptr_2m_valid(child_ptr)) by { container_pages_wf_container_at(krnl.ctn_mp, krnl.pg_arr, child_ptr); };
        assert({
            &&& krnl.cpu_offline_mp.dom().contains(cpu_offline_flags_ptr(child_ptr))
            &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(child_ptr)).owning_ctn.view() == child_ptr
            &&& krnl.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(child_ptr)).ctn_depth.view() == krnl.ctn_mp.spec_index(child_ptr).view_rodata().view().depth
        }) by { container_cpu_offline_flags_wf_container_at(krnl.ctn_mp, krnl.cpu_offline_mp, child_ptr); };
    }
    let flags_ptr = child_ptr + 4096;
    let Tracked(flag_lock_perm) = krnl.wlock_cpu_offline_flag(flags_ptr, target_cpu_id, Tracked(lctx));
    let child_ro = krnl.ctn_mp.borrow_rodata(child_ptr);
    let cpu_set_ptr = child_ro.borrow().cpu_set;
    proof { assert(krnl.cpu_set_mp.dom().contains(cpu_set_ptr) && krnl.cpu_set_mp.spec_index(cpu_set_ptr).inv()) by { container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, child_ptr); cpu_set_objects_wf_at(krnl.cpu_set_mp, cpu_set_ptr); }; }
    proof {
        // A marked set belongs to a marked child, whose killer write-holds the caller container held here; that
        // killer's process lock would then be held here too.
        assert(!krnl.cpu_set_mp.spec_index(cpu_set_ptr).being_killed()) by {
            container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, child_ptr); cpu_set_kill_mark_wf_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, cpu_set_ptr);
            container_kill_mark_wf_at(krnl.ctn_mp, krnl.prc_mp, child_ptr); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), caller_ptr);
            if krnl.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() {
                krnl.prc_mp.typed_lock_map_aligned_locked_at(lctx.process_lock_map(), lctx.thread_id(), krnl.ctn_mp.spec_index(child_ptr).killer_info()->Some_0.prc_ptr);
            }
        };
    }
    let Tracked(cpu_set_lock_perm) = krnl.wlock_cpu_set(cpu_set_ptr, Tracked(lctx));
    let cpu_set = krnl.cpu_set_mp.borrow_typed(cpu_set_ptr, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&cpu_set_lock_perm));
    let result = if !cpu_set.owned_cpus.contains(target_cpu_id) { RetValueType::ErrorCpuOwnerMismatch }
        else if cpu_set.owned_cpus.is_off(target_cpu_id) { RetValueType::ErrorCpuAlreadyOff }
        else { RetValueType::Success };
    let pending = krnl.cpu_offline_mp.read_flag(flags_ptr, target_cpu_id, Tracked(&flag_lock_perm));
    proof {
        assert(result == cpu_offline_request_child_syscall_result(kernel_k_to_kernel_u(entry), kernel_k_to_kernel_u(mid), cpu_id, child_idx, target_cpu_id)
            && (result is Success ==> pending == cpu_offline_request_child_pending(kernel_k_to_kernel_u(mid), target_cpu_id))) by {
            container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, target_cpu_id); container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, child_ptr, target_cpu_id);
            cpu_offline_request_child_result_from_k(&entry, &mid, cpu_id, child_idx, target_cpu_id, result, pending);
        };
        assert(result is Success ==> {
            &&& krnl.cpu_arr.spec_index(target_cpu_id).view().view().view().owning_ctn == child_ptr
            &&& !(krnl.cpu_arr.spec_index(target_cpu_id).view().view().view().state is Off)
            &&& target_cpu_id != cpu_id
        }) by {
            container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, target_cpu_id); container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, child_ptr, target_cpu_id);
        };
    }
    let success = if let RetValueType::Success = result { true } else { false };
    if !success || pending {
        krnl.wunlock_container(caller_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_cpu_set(cpu_set_ptr, Tracked(lctx), Tracked(cpu_set_lock_perm));
        krnl.wunlock_cpu_offline_flag(flags_ptr, target_cpu_id, Tracked(lctx), Tracked(flag_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, caller_ptr);
        }
        return result;
    }
    // The parent container's release is the section's serialization point and still its first release (it needs the
    // Acquire phase and ends it). The target, a cpu of the child container, may be halted: the wake-up IPI, sent after that
    // release, while this cpu holds the request cell and before the request bit turns on, makes it run its offline check,
    // which waits for the cell.
    krnl.wunlock_container(caller_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
    if target_cpu_id != cpu_id {
        let ghost pre_send = *krnl;
        ipi_wake_for_work(target_cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(&*lctx));
        proof {
            cpu_op_wf_at(pre_send.cpu_op.view().view(), pre_send.cpu_arr, target_cpu_id);
            ipi_wake_for_work_implies_inv_preserved(pre_send, *krnl, target_cpu_id);
        }
    }
    let ghost request_pre = *krnl;
    krnl.cpu_offline_mp.set_flag(flags_ptr, target_cpu_id, true, Tracked(&*lctx), Tracked(&flag_lock_perm));
    proof {
        assert(cpu_offline_request_eof_transition_framing(request_pre, *krnl, flags_ptr, target_cpu_id, child_ptr)) by { reveal(cpu_offline_request_eof_transition_framing); };
        cpu_offline_request_eof(request_pre, *krnl, flags_ptr, target_cpu_id, child_ptr);
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(UnLockedMap::typed_flag_lock_map_aligned); };
    }
    krnl.wunlock_cpu_set(cpu_set_ptr, Tracked(lctx), Tracked(cpu_set_lock_perm));
    krnl.wunlock_cpu_offline_flag(flags_ptr, target_cpu_id, Tracked(lctx), Tracked(flag_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
    proof {
        assert(kernel_cpu_offline_request_changed(&steps.snapshot_k(), &*krnl, cpu_id, child_ptr, target_cpu_id, true)) by { reveal(kernel_cpu_offline_request_changed); };
        steps.end_kernel_step_cpu_offline_request_changed(&*krnl, &*lctx, cpu_id, child_ptr, target_cpu_id, true);
        cpu_offline_request_child_step_from_u(kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, child_ptr, target_cpu_id);
    }
    RetValueType::Success
}
}

// ---- syscall_cpu_online_child_locked.rs ----
verus! {
/// With `cpu_id` and the caller's live, non-zombie container `caller_ptr` write-held since the container lock step, at the start
/// of the call's second section, brings `target_cpu_id`, an Off cpu of the `child_idx`-th child, back to Idle under the child's
/// cpu-set and the Off-cpu locks, releases the caller's container, wakes `target_cpu_id` with an IPI while still holding it, and
/// releases every other lock. `entry` is the call's entry state.
pub(super) fn cpu_online_child_locked(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, child_idx: usize, target_cpu_id: CpuId,
    caller_ptr: RwLockContainerPtr, Tracked(cpu_lock_perm): Tracked<LockPerm>, Tracked(container_lock_perm): Tracked<LockPerm>, Ghost(entry): Ghost<KernelK>,
) -> (ret: RetValueType)
    requires
        index_valid(NUM_CPUS, cpu_id),
        index_valid(NUM_CPUS, target_cpu_id),
        cpu_present(target_cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(steps).snapshot_k() == *old(krnl),
        old(lctx).lock_phase() is Acquire,
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(krnl).ctn_mp.perms_wf(),
        !old(krnl).ctn_mp.spec_index(caller_ptr).view_ghost().owned_prcs.view().is_empty(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        ({
            let cpu_lock = old(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu = cpu_lock.view().view();
            &&& cpu_lock.locking_thread() == RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: cpu_lock_perm.token() }
            &&& cpu_lock_perm.state() is WriteLock
            &&& cpu_lock_perm.thread_id() == old(lctx).thread_id()
            &&& cpu.state is Running
            &&& !cpu_lock.being_killed()
            &&& cpu.owning_ctn == caller_ptr
            &&& cpu.current_prc is Some
            &&& old(krnl).prc_mp.dom().contains(cpu.current_prc->Some_0)
        }),
        ({
            let c = old(krnl).ctn_mp.spec_index(caller_ptr);
            let prc_ptr = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_prc->Some_0;
            &&& old(krnl).ctn_mp.dom().contains(caller_ptr)
            &&& c.locking_thread() == RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: container_lock_perm.token() }
            &&& c.inv()
            &&& !c.being_killed()
            &&& !c.view().zombie
            &&& c.write_owner_u() == Some(LockOwnerId::Some(old(krnl).prc_mp.spec_index(prc_ptr).view_rodata().view().depth))
            &&& container_lock_perm.state() is WriteLock
            &&& container_lock_perm.thread_id() == old(lctx).thread_id()
            &&& child_idx < c.view().children.view().len()
        }),
        typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), caller_ptr, TypedLockMode::Write),
        old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
        old(lctx).container_lock_map().dom() =~= set![caller_ptr],
        old(lctx).page_lock_map().dom().is_empty(),
        old(lctx).pcid_needflush_lock_map().dom().is_empty(),
        old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        old(lctx).process_lock_map().dom().is_empty(),
        old(lctx).thread_lock_map().dom().is_empty(),
        old(lctx).endpoint_lock_map().dom().is_empty(),
        old(lctx).scheduler_lock_map().dom().is_empty(),
        old(lctx).pcid_counter_lock_map().dom().is_empty(),
        old(lctx).pcid_allocator_lock_map().dom().is_empty(),
        old(lctx).cpu_set_lock_map().dom().is_empty(),
        old(lctx).pagetable_lock_map().dom().is_empty(),
        old(lctx).pagetable_window_lock_map().dom().is_empty(),
        old(lctx).iommu_table_lock_map().dom().is_empty(),
        old(lctx).iommu_root_table_lock_map().dom().is_empty(),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        cpu_array_wf(entry.cpu_arr, entry.dflt_pt.view()),
        process_cpu_wf(entry.prc_mp, entry.cpu_arr),
        ({
            let cpu = entry.cpu_arr.spec_index(cpu_id).view();
            let caller = entry.ctn_mp.spec_index(caller_ptr);
            &&& cpu.view().view().state is Running
            &&& !cpu.being_killed()
            &&& cpu.view().view().owning_ctn == caller_ptr
            &&& entry.ctn_mp.dom().contains(caller_ptr)
            &&& !caller.being_killed()
            &&& !(caller.write_owner_u() is Some && caller.write_owner_u()->Some_0 < LockOwnerId::Some(cpu.view().view().prc_depth))
        }),
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(steps).snapshot_k() == *final(krnl),
        final(krnl).inv(),
        final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        !(ret is CpuIdle || ret is ErrorContainerKilled || ret is ErrorContainerLockOrderConflict),
        ret is Success ==> cpu_online_child_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, target_cpu_id)
            && cpu_online_child_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id, target_cpu_id),
        !(ret is Success) ==> container_release_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id)
            && container_release_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id),
        final(krnl).all_objects_unlocked(final(lctx)),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).no_locks_held(),
        ret == cpu_online_child_syscall_result(kernel_k_to_kernel_u(entry), kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id, child_idx, target_cpu_id),
{
    let ghost mid = steps.snapshot_k();
    let caller = krnl.ctn_mp.borrow_typed(caller_ptr, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(&container_lock_perm));
    proof { caller.children.wf_implies_view_len_eq_len(); }
    let child_ptr = caller.children.get(child_idx);
    proof {
        assert({
            &&& krnl.ctn_mp.dom().contains(child_ptr)
            &&& krnl.ctn_mp.spec_index(child_ptr).view_rodata().view().parent == Some(caller_ptr)
            &&& child_ptr != caller_ptr
        }) by { container_children_parent_wf_at(krnl.rt_ctn, krnl.ctn_mp, caller_ptr, child_ptr); container_root_wf_at(krnl.rt_ctn, krnl.ctn_mp, child_ptr); container_root_wf_at(krnl.rt_ctn, krnl.ctn_mp, krnl.rt_ctn); };
    }
    let child_ro = krnl.ctn_mp.borrow_rodata(child_ptr);
    let cpu_set_ptr = child_ro.borrow().cpu_set;
    proof { assert(krnl.cpu_set_mp.dom().contains(cpu_set_ptr) && krnl.cpu_set_mp.spec_index(cpu_set_ptr).inv()) by { container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, child_ptr); cpu_set_objects_wf_at(krnl.cpu_set_mp, cpu_set_ptr); }; }
    proof {
        // A marked set belongs to a marked child, whose killer write-holds the caller container held here; that
        // killer's process lock would then be held here too.
        assert(!krnl.cpu_set_mp.spec_index(cpu_set_ptr).being_killed()) by {
            container_cpu_set_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, child_ptr); cpu_set_kill_mark_wf_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.prc_mp, cpu_set_ptr);
            container_kill_mark_wf_at(krnl.ctn_mp, krnl.prc_mp, child_ptr);
            if krnl.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() {
                krnl.prc_mp.typed_lock_map_aligned_locked_at(lctx.process_lock_map(), lctx.thread_id(), krnl.ctn_mp.spec_index(child_ptr).killer_info()->Some_0.prc_ptr);
            }
        };
    }
    let Tracked(cpu_set_lock_perm) = krnl.wlock_cpu_set(cpu_set_ptr, Tracked(lctx));
    let cpu_set = krnl.cpu_set_mp.borrow_typed(cpu_set_ptr, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&cpu_set_lock_perm));
    let result = if !cpu_set.owned_cpus.contains(target_cpu_id) { RetValueType::ErrorCpuOwnerMismatch }
        else if !cpu_set.owned_cpus.is_off(target_cpu_id) { RetValueType::ErrorCpuNotOff }
        else { RetValueType::Success };
    proof {
        assert(result == cpu_online_child_syscall_result(kernel_k_to_kernel_u(entry), kernel_k_to_kernel_u(mid), cpu_id, child_idx, target_cpu_id)) by {
            cpu_online_child_result_from_k(&entry, &mid, cpu_id, child_idx, target_cpu_id, result);
        };
    }
    let success = if let RetValueType::Success = result { true } else { false };
    if !success {
        krnl.wunlock_container(caller_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
        krnl.wunlock_cpu_set(cpu_set_ptr, Tracked(lctx), Tracked(cpu_set_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, caller_ptr);
        }
        return result;
    }
    proof {
        assert({
            &&& krnl.cpu_arr.spec_index(target_cpu_id).view().view().view().state is Off
            &&& krnl.cpu_arr.spec_index(target_cpu_id).view().view().view().owning_ctn == child_ptr
            &&& target_cpu_id != cpu_id
            &&& !lctx.cpu_lock_map().dom().contains(target_cpu_id)
        }) by { container_cpu_wf_container_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, child_ptr, target_cpu_id); };
    }
    let Tracked(target_lock_perm) = krnl.wlock_off_cpu(target_cpu_id, cpu_set_ptr, Tracked(lctx));
    proof { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, target_cpu_id); }
    krnl.wunlock_container(caller_ptr, Tracked(&mut *lctx), Tracked(container_lock_perm));
    let ghost old_target_lock_id = krnl.cpu_arr.lock_id_by_index(target_cpu_id);
    let ghost online_pre = *krnl;
    {
        let cpu_set_mut = krnl.cpu_set_mp.borrow_mut_typed(cpu_set_ptr, Ghost(lctx.cpu_set_lock_map()), Tracked(&*lctx), Tracked(&cpu_set_lock_perm));
        cpu_set_mut.owned_cpus.mark_on(target_cpu_id);
        let target_cpu = krnl.cpu_arr.borrow_mut_typed(target_cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&target_lock_perm));
        target_cpu.publish_idle_from_off();
    }
    proof { lctx.update_lock_id(KernelObjId::Cpu(target_cpu_id), old_target_lock_id, krnl.cpu_arr.lock_id_by_index(target_cpu_id)); }
    krnl.cpu_arr.wake_remote(target_cpu_id, Tracked(krnl.cpu_op.borrow_mut()), Tracked(&*lctx), Tracked(&target_lock_perm));
    proof {
        assert(cpu_online_child_eof_transition_framing(online_pre, *krnl, cpu_set_ptr, target_cpu_id, child_ptr)) by { reveal(cpu_online_child_eof_transition_framing); };
        cpu_online_child_eof(online_pre, *krnl, cpu_set_ptr, target_cpu_id, child_ptr);
    }
    krnl.wunlock_cpu(target_cpu_id, Tracked(lctx), Tracked(target_lock_perm));
    krnl.wunlock_cpu_set(cpu_set_ptr, Tracked(lctx), Tracked(cpu_set_lock_perm));
    krnl.wunlock_own_cpu(cpu_id, Tracked(lctx), Tracked(cpu_lock_perm));
    proof {
        assert(krnl.cpu_op.view().view() =~= steps.snapshot_k().cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(steps.snapshot_k().cpu_arr.spec_index(cpu_id).value.view().view().state))
            .update(target_cpu_id as int, CpuOpState::Idle));
        assert(kernel_cpu_online_changed(&steps.snapshot_k(), &*krnl, cpu_id, child_ptr, target_cpu_id, true)) by { reveal(kernel_cpu_online_changed); };
        steps.end_kernel_step_cpu_online_changed(&*krnl, &*lctx, cpu_id, child_ptr, target_cpu_id, true);
        cpu_online_child_step_from_u(kernel_k_to_kernel_u(mid), kernel_k_to_kernel_u(*krnl), cpu_id, child_ptr, target_cpu_id);
    }
    RetValueType::Success
}
}
