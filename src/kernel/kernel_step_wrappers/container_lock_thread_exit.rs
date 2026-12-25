use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;

verus! {
/// A thread exit that keeps the exiting cpu write-held in its step projects that cpu, once released with its container
/// (`cpu_and_container_unlocked`), unlocked and idle.
proof fn kernel_thread_exit_fields_cpu_held_implies_u_cpu_array(pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool)
    requires kernel_thread_exit_fields(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let cpus = old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] });
            cpu_and_container_unlocked(kernel_k_to_kernel_u(*post), cpu_id).cpu_arr
                == cpus.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..cpus[cpu_id as int] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let released = cpu_and_container_unlocked(kernel_k_to_kernel_u(*post), cpu_id);
    let cpus = old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] });
    assert(index_valid(NUM_CPUS, cpu_id)) by { reveal(kernel_thread_exit_fields); };
    kernel_cpu_projection_at(post, cpu_id); kernel_cpu_projection_at(pre, cpu_id);
    assert_seqs_equal!(released.cpu_arr == cpus.update(cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..cpus[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(post, i as usize); kernel_cpu_projection_at(pre, i as usize); }
        reveal(kernel_thread_exit_fields);
    });
}

/// The exit of the thread `thrd_ptr` of a container's root process `prc_ptr` that releases the process while the cpu and the
/// container `ctn_ptr` stay write-held by the cpu projects, once the cpu and the container are released
/// (`cpu_and_container_unlocked`), to `kernel_u_thread_exit_changed` from the snapshot with the cpu, the container, and the
/// process unlocked and the cpu on its trap path; the projection meets the container release step's precondition.
pub proof fn kernel_thread_exit_fields_and_process_unlock_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool,
)
    requires
        process_pcid_counter_wf(pre.ctn_mp, pre.prc_mp, pre.pcid_counters_mp),
        process_objects_wf(pre.prc_mp),
        pcid_counters_objects_wf(pre.pcid_counters_mp),
        container_pcid_allocator_wf(pre.ctn_mp, pre.pcid_allc_mp),
        pcid_allocator_pcid_counters_wf(pre.pcid_allc_mp, pre.pcid_counters_mp),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        kernel_thread_exit_fields(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn == ctn_ptr,
        post.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> {
            &&& post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
            &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
        },
        post.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        post.ctn_mp.spec_index(ctn_ptr).write_owner_u() is Some,
        post.prc_mp.spec_index(prc_ptr).locking_thread() is None,
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            kernel_u_thread_exit_changed(KernelU {
                cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] }),
                ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
                prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
                ..old_u
            }, cpu_and_container_unlocked(kernel_k_to_kernel_u(*post), cpu_id), cpu_id, thrd_ptr, flushed_default_pcid)
        }),
        container_release_step_pre(kernel_k_to_kernel_u(*post), cpu_id),
        kernel_k_to_kernel_u(*post).cpu_arr[cpu_id as int].op is InStep,
        kernel_k_to_kernel_u(*post).ctn_mp[ctn_ptr].write_owner == kernel_k_to_kernel_u(*pre).ctn_mp[ctn_ptr].write_owner,
{
    assert(pre.prc_mp.dom().contains(prc_ptr) && !pre.prc_mp.spec_index(prc_ptr).view().zombie) by { reveal(kernel_thread_exit_fields); };
    process_pcid_counter_wf_implies_sole_live_holder_count(pre, prc_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let mode = LockStateU::Unlocked;
    let pre_u = KernelU {
        cpu_arr: old_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: mode, op: CpuOpState::Trap, ..old_u.cpu_arr[cpu_id as int] }),
        ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: mode, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }),
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
        ..old_u
    };
    let post_u = kernel_k_to_kernel_u(*post);
    let released = cpu_and_container_unlocked(post_u, cpu_id);
    assert(pre.thrd_mp.dom().contains(thrd_ptr) && pre.ctn_mp.dom().contains(ctn_ptr) && post.ctn_mp.dom().contains(ctn_ptr) && index_valid(NUM_CPUS, cpu_id)
        && post_u.cpu_arr[cpu_id as int].owning_ctn == ctn_ptr) by {
        reveal(kernel_thread_exit_fields); kernel_cpu_projection_at(pre, cpu_id); kernel_cpu_projection_at(post, cpu_id);
    };
    kernel_thread_projection_at(pre, thrd_ptr);
    kernel_process_projection_at(pre, prc_ptr);
    kernel_cpu_projection_at(post, cpu_id);
    kernel_container_projection_at(post, ctn_ptr);
    kernel_container_projection_at(pre, ctn_ptr);
    assert(post.cpu_op.view().view()[cpu_id as int] is InStep) by { reveal(kernel_thread_exit_fields); };
    assert(post.cpu_arr.spec_index(cpu_id).value.view().view().current_thrd is None) by { reveal(kernel_thread_exit_fields); };
    assert(container_release_step_pre(post_u, cpu_id)) by { reveal(container_release_step_pre); };
    assert(released.iommu_root_table == pre_u.iommu_root_table) by { reveal(kernel_thread_exit_fields); reveal(IommuRootTable::to_u); };
    assert(kernel_u_thread_exit_changed(pre_u, released, cpu_id, thrd_ptr, flushed_default_pcid)) by {
        kernel_thread_exit_fields_cpu_held_implies_u_cpu_array(pre, post, cpu_id, thrd_ptr, flushed_default_pcid);
        kernel_thread_exit_fields_and_unlocks_implies_u_container_map(pre, post, cpu_id, ctn_ptr, prc_ptr, thrd_ptr, flushed_default_pcid, true, false);
        kernel_thread_exit_fields_and_unlocks_implies_u_process_map(pre, post, cpu_id, prc_ptr, thrd_ptr, flushed_default_pcid, true);
        kernel_thread_exit_fields_and_unlocks_implies_u_thread_map(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true);
        kernel_thread_exit_fields_and_unlocks_implies_u_endpoint_map(pre, post, cpu_id, thrd_ptr, flushed_default_pcid, true);
        let zombie = old_u.prc_mp.spec_index(prc_ptr).owned_thrds.remove_value(thrd_ptr).len() == 0;
        let pcid = old_u.prc_mp.spec_index(prc_ptr).pcid;
        assert(released.ctn_mp == Map::new(pre_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
            let container = pre_u.ctn_mp.spec_index(c);
            let quota_4k = if container.owned_pgs.contains(thrd_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k };
            if c == ctn_ptr {
                ContainerU {
                    zombie: container.zombie || (zombie && container.root_prc == prc_ptr), owned_thrds: container.owned_thrds.remove(thrd_ptr), quota_4k,
                    free_pcids: if zombie && process_sole_live_pcid_holder(old_u, prc_ptr) { container.free_pcids.push(pcid) } else { container.free_pcids }, ..container
                }
            } else { ContainerU { quota_4k, ..container } }
        })) by {
            assert_maps_equal!(released.ctn_mp, Map::new(pre_u.ctn_mp.dom(), |c: RwLockContainerPtr| {
                let container = pre_u.ctn_mp.spec_index(c);
                let quota_4k = if container.owned_pgs.contains(thrd_ptr) { (container.quota_4k + 1) as usize } else { container.quota_4k };
                if c == ctn_ptr {
                    ContainerU {
                        zombie: container.zombie || (zombie && container.root_prc == prc_ptr), owned_thrds: container.owned_thrds.remove(thrd_ptr), quota_4k,
                        free_pcids: if zombie && process_sole_live_pcid_holder(old_u, prc_ptr) { container.free_pcids.push(pcid) } else { container.free_pcids }, ..container
                    }
                } else { ContainerU { quota_4k, ..container } }
            }));
        };
        assert(pre_u.prc_mp.spec_index(prc_ptr) == (ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] })) by {
            vstd::map::lemma_map_insert_same(old_u.prc_mp, prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] });
        };
        assert(process_sole_live_pcid_holder(pre_u, prc_ptr) == process_sole_live_pcid_holder(old_u, prc_ptr)) by {
            if process_sole_live_pcid_holder(pre_u, prc_ptr) {
                assert_maps_equal!(old_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, old_u.prc_mp[prc_ptr]));
            }
        };
        reveal(kernel_thread_exit_fields); reveal(kernel_u_thread_exit_changed);
    };
}
} // verus!
