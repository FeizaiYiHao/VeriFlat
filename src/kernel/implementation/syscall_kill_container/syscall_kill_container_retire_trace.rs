use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::*;
#[cfg(verus_keep_ghost)]
use super::super::syscall_kill_process::syscall_kill_process_spec::kill_killer;

verus! {
/// The killer on `cpu_id` write-holding its cpu, its cpu's container, its process `prc_ptr`, itself `thrd_ptr`,
/// and the marked container `ctn_ptr` below its cpu's container it retires, which has a parent and owns no child
/// and no process, satisfies the container kill's step precondition on `krnl` with that container retiring.
pub(crate) proof fn kill_container_retire_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == lctx.cpu_id(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_process == Some(prc_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container != ctn_ptr,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Retire),
        krnl.ctn_mp.spec_index(ctn_ptr).being_killed(),
        krnl.ctn_mp.spec_index(ctn_ptr).view().uppertree_seq.view().contains(krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container),
        krnl.ctn_mp.spec_index(ctn_ptr).view().children.view().len() == 0,
        krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_processes.view().is_empty(),
    ensures
        krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent is Some,
        krnl.ctn_mp.dom().contains(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent->Some_0),
        krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_threads.view() == Set::<RwLockThreadPtr>::empty(),
        krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_indirect_threads.view() == Set::<RwLockThreadPtr>::empty(),
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let target = u.container_map[ctn_ptr];
            &&& kill_container_middle_step_pre(u, cpu_id)
            &&& kill_killer(u, cpu_id) == thrd_ptr
            &&& kill_container_target(u, cpu_id) == ctn_ptr
            &&& kill_container_stage(u, cpu_id) is Retire
            &&& u.cpu_array[cpu_id as int].owning_container == krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container
            &&& target.children.len() == 0
            &&& target.owned_processes.is_empty()
            &&& target.parent == krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent
            &&& u.container_map.dom().contains(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent->Some_0)
        }),
{
    let owner = krnl.cpu_arr.spec_index(cpu_id).view().view().view().owning_container;
    write_held_context_implies_projected_context_write_locked(krnl, lctx, cpu_id, prc_ptr, thrd_ptr, None); kernel_cpu_projection_at(krnl, cpu_id);
    krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), owner); krnl.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), ctn_ptr);
    krnl.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr); krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    kernel_process_projection_at(krnl, prc_ptr); kernel_thread_projection_at(krnl, thrd_ptr);
    assert(krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    container_without_children_and_processes_owns_no_threads(*krnl, ctn_ptr);
    assert(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent is Some
        && krnl.ctn_mp.dom().contains(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent->Some_0)) by { container_objects_wf_at(krnl.ctn_mp, ctn_ptr); container_root_wf_at(krnl.rt_ctn, krnl.ctn_mp, ctn_ptr); reveal(container_children_parent_wf); };
    kernel_container_projection_at(krnl, owner); kernel_container_projection_at(krnl, ctn_ptr); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    reveal(kill_container_middle_step_pre);
}

/// Retiring the empty marked container `ctn_ptr` with parent `parent_ptr`, from `pre` with its PCID allocator free
/// through `locked` with that allocator write-held by `cpu_id`, which gives its pages to the killer's container and
/// raises that container's 4K and 2M quota by 5 and 2 to `quota_4k` and `quota_2m`, and walking the parent again is a middle step
/// of the container kill.
pub(crate) proof fn kill_container_retire_step_from_u(
    pre: KernelU, locked: KernelU, retired: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr,
    owner_ptr: RwLockContainerPtr, quota_4k: usize, quota_2m: usize,
)
    requires
        pre.container_map.dom().contains(ctn_ptr),
        pre.container_map[ctn_ptr].pcid_allocator_lock is Unlocked,
        locked == (KernelU { container_map: pre.container_map.insert(ctn_ptr, ContainerU { pcid_allocator_lock: LockStateU::WriteLocked { writer: cpu_id }, ..pre.container_map[ctn_ptr] }), ..pre }),
        kill_container_middle_step_pre(locked, cpu_id),
        kill_killer(locked, cpu_id) == thrd_ptr,
        kill_container_target(locked, cpu_id) == ctn_ptr,
        kill_container_stage(locked, cpu_id) is Retire,
        locked.cpu_array[cpu_id as int].owning_container == owner_ptr,
        owner_ptr != ctn_ptr,
        locked.container_map[ctn_ptr].children.len() == 0,
        locked.container_map[ctn_ptr].owned_processes.is_empty(),
        locked.container_map[ctn_ptr].parent == Some(parent_ptr),
        locked.container_map.dom().contains(parent_ptr),
        locked.container_map[owner_ptr].quota_4k + 5 == quota_4k,
        locked.container_map[owner_ptr].quota_2m + 2 == quota_2m,
        ({
            let target = locked.container_map[ctn_ptr];
            retired == (KernelU {
                container_map: Map::new(locked.container_map.dom().remove(ctn_ptr), |c: RwLockContainerPtr| {
                    let container = locked.container_map[c];
                    ContainerU {
                        children: if c == parent_ptr { container.children.remove_value(ctn_ptr) } else { container.children },
                        subtree_set: if target.uppertree_seq.contains(c) { container.subtree_set.remove(ctn_ptr) } else { container.subtree_set },
                        owned_pages: if c == owner_ptr { container.owned_pages.union(target.owned_pages) } else { container.owned_pages },
                        quota_4k: if c == owner_ptr { quota_4k } else { container.quota_4k },
                        quota_2m: if c == owner_ptr { quota_2m } else { container.quota_2m },
                        ..container
                    }
                }),
                ..locked
            })
        }),
        post == (KernelU {
            thread_map: retired.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: kill_container_progress(parent_ptr, ContainerKillStage::Walk), ..retired.thread_map[thrd_ptr] }),
            ..retired
        }),
    ensures
        kill_container_middle_step(KernelStep { old_u: pre, new_u: post }, cpu_id),
        kill_container_middle_step_pre(pre, cpu_id),
        kill_container_retire_step(pre, post, cpu_id),
{
    let target = pre.container_map[ctn_ptr];
    assert(retired.container_map =~= Map::new(pre.container_map.dom().remove(ctn_ptr), |c: RwLockContainerPtr| {
        let container = pre.container_map[c];
        ContainerU {
            children: if c == parent_ptr { container.children.remove_value(ctn_ptr) } else { container.children },
            subtree_set: if target.uppertree_seq.contains(c) { container.subtree_set.remove(ctn_ptr) } else { container.subtree_set },
            owned_pages: if c == owner_ptr { container.owned_pages.union(target.owned_pages) } else { container.owned_pages },
            quota_4k: if c == owner_ptr { quota_4k } else { container.quota_4k },
            quota_2m: if c == owner_ptr { quota_2m } else { container.quota_2m },
            ..container
        }
    }));
    assert(kill_container_middle_step_pre(pre, cpu_id) && post.container_map[owner_ptr].quota_4k == quota_4k && post.container_map[owner_ptr].quota_2m == quota_2m) by { reveal(kill_container_middle_step_pre); };
    reveal(kill_container_retire_step);
}
} // verus!
