use vstd::prelude::*;
use crate::*;
use super::share_mapping_4k_spec::*;
use super::mmap_4k_build_structure::MissingPageTableLevel;
use super::mmap_4k_build_structure_spec::*;

verus! {
/// The caller write-holding its cpu, the progress thread, and the share threads projects its share objects with their
/// K anchors, as a leaf step from `source` into `target` requires.
pub proof fn share_4k_leaf_step_pre_from_k(krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, progress_thread: RwLockThreadPtr, source_thread: RwLockThreadPtr, source: RwLockProcessPtr, target: RwLockProcessPtr)
    requires
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(progress_thread),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), progress_thread, TypedLockMode::Write),
        krnl.thrd_mp.spec_index(progress_thread).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { .. }),
        krnl.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin matches Share4kOrigin::IpcPages { peer }
            ==> krnl.thrd_mp.spec_index(peer).view().state is IPC_TRANSIT && krnl.thrd_mp.spec_index(peer).view().state->IPC_TRANSIT_partner == progress_thread,
        krnl.thrd_mp.dom().contains(source_thread),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), source_thread, TypedLockMode::Write),
        krnl.thrd_mp.dom().contains(share_4k_objects_k(*krnl, cpu_id).quota_thread),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), share_4k_objects_k(*krnl, cpu_id).quota_thread, TypedLockMode::Write),
        krnl.ctn_mp.dom().contains(share_4k_objects_k(*krnl, cpu_id).target_container),
        share_4k_objects_k(*krnl, cpu_id).source_thread == source_thread,
        share_4k_objects_k(*krnl, cpu_id).target == target,
        krnl.thrd_mp.spec_index(source_thread).view().owning_proc == source,
        krnl.prc_mp.dom().contains(target),
        krnl.prc_mp.spec_index(target).view_rodata().view().owning_container == share_4k_objects_k(*krnl, cpu_id).target_container,
        share_4k_objects_k(*krnl, cpu_id).transfer_source matches Some(s) ==> krnl.ctn_mp.spec_index(share_4k_objects_k(*krnl, cpu_id).target_container).view_rodata().view().parent == Some(s),
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let objects = share_4k_objects(u, cpu_id);
            &&& share_4k_locked(u, cpu_id)
            &&& u.cpu_array[cpu_id as int].current_thread == Some(progress_thread)
            &&& objects.source_thread == source_thread
            &&& objects.target == target
            &&& u.process_map[target].owning_container == objects.target_container
            &&& objects.transfer_source matches Some(s) ==> u.container_map.dom().contains(objects.target_container) && u.container_map[objects.target_container].parent == Some(s)
            &&& u.thread_map.dom().contains(source_thread)
            &&& u.thread_map[source_thread].owning_proc == source
        }),
{ share_4k_write_held_implies_share_4k_locked_and_objects_projected(krnl, lctx, cpu_id); }

/// Copying the next recorded source entry into the target table is the leaf step on `pre`/`post`.
pub proof fn share_4k_leaf_step_from_u(
    pre: KernelU, post: KernelU, cpu_id: CpuId, progress_thread: RwLockThreadPtr, source_thread: RwLockThreadPtr, source: RwLockProcessPtr, target: RwLockProcessPtr, source_va: VAddr,
    target_va: VAddr, progress: Option<SyscallProgress>, new_progress: Option<SyscallProgress>,
)
    requires
        ({
            let objects = share_4k_objects(pre, cpu_id);
            &&& share_4k_locked(pre, cpu_id)
            &&& pre.cpu_array[cpu_id as int].current_thread == Some(progress_thread)
            &&& objects.source_thread == source_thread
            &&& objects.target == target
            &&& pre.process_map[target].owning_container == objects.target_container
            &&& objects.transfer_source matches Some(s) ==> pre.container_map.dom().contains(objects.target_container) && pre.container_map[objects.target_container].parent == Some(s)
            &&& pre.thread_map.dom().contains(source_thread)
            &&& pre.thread_map[source_thread].owning_proc == source
        }),
        progress is Some,
        progress->Some_0 is Share4k,
        progress->Some_0->Share4k_shared < progress->Some_0->Share4k_source_range.len,
        progress->Some_0->Share4k_shared < progress->Some_0->Share4k_target_range.len,
        progress->Some_0->Share4k_source_range.view()[progress->Some_0->Share4k_shared as int] == source_va,
        progress->Some_0->Share4k_target_range.view()[progress->Some_0->Share4k_shared as int] == target_va,
        new_progress == share_4k_progress_after_leaf(progress),
        progress->Some_0->Share4k_origin is IpcPages || progress->Some_0->Share4k_origin is ShareCaller4k ==> pre.process_map[target].pagetable->Some_0.lock_state.read_held_by(cpu_id),
        !(progress->Some_0->Share4k_origin is IpcPages || progress->Some_0->Share4k_origin is ShareCaller4k) ==> pre.process_map[target].pagetable->Some_0.lock_state == (LockStateU::WriteLocked { writer: cpu_id }),
        source != target,
        ({
            &&& pre.process_map.dom().contains(source) && pre.process_map.dom().contains(target)
            &&& pre.process_map[source].pagetable is Some && pre.process_map[target].pagetable is Some
            &&& (pre.process_map[source].pagetable->Some_0.lock_state is ReadLocked || pre.process_map[source].pagetable->Some_0.lock_state is WriteLocked)
            &&& (pre.process_map[target].pagetable->Some_0.lock_state is ReadLocked || pre.process_map[target].pagetable->Some_0.lock_state is WriteLocked)
            &&& pre.process_map[source].pagetable->Some_0.mapping_4k.dom().contains(source_va)
            &&& !pre.process_map[target].pagetable->Some_0.mapping_4k.dom().contains(target_va)
            &&& pre.thread_map.dom().contains(progress_thread)
            &&& pre.thread_map[progress_thread].syscall_progress == progress
            &&& post == (KernelU {
                thread_map: pre.thread_map.insert(progress_thread, ThreadU { syscall_progress: new_progress, ..pre.thread_map[progress_thread] }),
                process_map: pre.process_map.insert(target, ProcessU {
                    pagetable: Some(PageTableU { mapping_4k: pre.process_map[target].pagetable->Some_0.mapping_4k.insert(target_va, pre.process_map[source].pagetable->Some_0.mapping_4k[source_va]),
                        ..pre.process_map[target].pagetable->Some_0 }), ..pre.process_map[target]
                }),
                ..pre
            })
        }),
    ensures
        share_4k_leaf_step_pre(pre, cpu_id),
        share_4k_leaf_step(pre, post, cpu_id),
{ reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_pre_at); reveal(share_4k_leaf_at); }

/// Copying the next recorded present source leaf into the absent target address of `target`, with both tables held by
/// this thread, the target table read-held for IPC and write-held otherwise, and advancing `progress_thread`'s share
/// progress is one share leaf step.
pub proof fn share_4k_leaf_step_from_k(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, progress_thread: RwLockThreadPtr, source_thread: RwLockThreadPtr, source: RwLockProcessPtr,
    target: RwLockProcessPtr, source_table: RwLockPageTableRoot, target_table: RwLockPageTableRoot, source_va: VAddr, target_va: VAddr,
)
    requires
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(progress_thread),
        pre.thrd_mp.dom().contains(progress_thread),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), progress_thread, TypedLockMode::Write),
        ({
            let progress = pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view();
            &&& progress matches Some(SyscallProgress::Share4k { .. })
            &&& progress->Some_0->Share4k_shared < progress->Some_0->Share4k_source_range.len
            &&& progress->Some_0->Share4k_shared < progress->Some_0->Share4k_target_range.len
            &&& progress->Some_0->Share4k_source_range.view()[progress->Some_0->Share4k_shared as int] == source_va
            &&& progress->Some_0->Share4k_target_range.view()[progress->Some_0->Share4k_shared as int] == target_va
            &&& post.thrd_mp.spec_index(progress_thread).view().syscall_progress.view() == share_4k_progress_after_leaf(progress)
        }),
        pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin matches Share4kOrigin::IpcPages { peer }
            ==> pre.thrd_mp.spec_index(peer).view().state is IPC_TRANSIT && pre.thrd_mp.spec_index(peer).view().state->IPC_TRANSIT_partner == progress_thread,
        pre.thrd_mp.dom().contains(source_thread),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), source_thread, TypedLockMode::Write),
        pre.thrd_mp.dom().contains(share_4k_objects_k(*pre, cpu_id).quota_thread),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), share_4k_objects_k(*pre, cpu_id).quota_thread, TypedLockMode::Write),
        pre.ctn_mp.dom().contains(share_4k_objects_k(*pre, cpu_id).target_container),
        share_4k_objects_k(*pre, cpu_id).source_thread == source_thread,
        share_4k_objects_k(*pre, cpu_id).target == target,
        pre.thrd_mp.spec_index(source_thread).view().owning_proc == source,
        pre.prc_mp.spec_index(target).view_rodata().view().owning_container == share_4k_objects_k(*pre, cpu_id).target_container,
        share_4k_objects_k(*pre, cpu_id).transfer_source matches Some(s) ==> pre.ctn_mp.spec_index(share_4k_objects_k(*pre, cpu_id).target_container).view_rodata().view().parent == Some(s),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        source != target,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(source).view().pagetable == source_table,
        pre.prc_mp.spec_index(target).view().pagetable == target_table,
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_table, TypedLockMode::Read) || typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_table, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_table, TypedLockMode::Read) || typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_table, TypedLockMode::Write),
        lctx.cpu_id() == cpu_id,
        pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is IpcPages || pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is ShareCaller4k
            ==> typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_table, TypedLockMode::Read),
        !(pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is IpcPages || pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is ShareCaller4k)
            ==> typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_table, TypedLockMode::Write),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k().dom().contains(source_va),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k()[source_va].present,
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k().dom().contains(target_va),
        *post == (KernelK { pg_arr: post.pg_arr, pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, progress_thread),
        post.thrd_mp.spec_index(progress_thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(progress_thread).view().syscall_progress, ..pre.thrd_mp.spec_index(progress_thread).view() }),
        post.thrd_mp.spec_index(progress_thread).locking_thread() == pre.thrd_mp.spec_index(progress_thread).locking_thread(),
        post.thrd_mp.spec_index(progress_thread).being_killed() == pre.thrd_mp.spec_index(progress_thread).being_killed(),
        post.pt_mp.unchanged_except(&pre.pt_mp, target_table),
        post.pt_mp.spec_index(target_table).locking_thread() == pre.pt_mp.spec_index(target_table).locking_thread(),
        post.pt_lower.view() == pre.pt_lower.view().insert(target_table, post.pt_lower.view().spec_index(target_table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k().insert(target_va, whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k()[source_va]),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_1g(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).lower.pagetable_window_locks,
        post.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts(),
    ensures
        share_4k_leaf_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        share_4k_leaf_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
{
    kernel_4k_mapping_copied_implies_u_step(pre, post, lctx, source, target, source_table, target_table, source_va, target_va, progress_thread);
    share_4k_leaf_step_pre_from_k(pre, lctx, cpu_id, progress_thread, source_thread, source, target);
    if pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is IpcPages || pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is ShareCaller4k {
        pre.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_table);
    } else {
        pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_table);
    }
    process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, target); kernel_process_projection_at(pre, target);
    share_4k_leaf_step_from_u(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id, progress_thread, source_thread, source, target, source_va, target_va,
        pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view(), post.thrd_mp.spec_index(progress_thread).view().syscall_progress.view());
}

/// Directory steps appended after range steps that start at `start` are range steps.
pub proof fn share_4k_range_steps_from_directory(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> share_4k_range_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            &&& share_4k_directory_step_pre(steps.view()[j].old_u, cpu_id)
            &&& share_4k_directory_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id)
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> share_4k_range_step(steps.view()[j], cpu_id),
{ reveal(share_4k_range_step); }

/// A leaf step pushed after range steps that start at `start` is a range step.
pub proof fn share_4k_range_steps_from_leaf(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> share_4k_range_step(before[j], cpu_id),
        steps.view() == before.push(steps.view().last()),
        share_4k_leaf_step_pre(steps.view().last().old_u, cpu_id),
        share_4k_leaf_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> share_4k_range_step(steps.view()[j], cpu_id),
{ reveal(share_4k_range_step); }

/// The running thread's share installs one target directory page funded by `quota_thrd_ptr` (`pre` to `mid`), moving its
/// backing page to the target container when there is a transfer source, and records the installed level in its progress
/// (`mid` to `post`); a new L2 page under L3 entry `(l4i, l3i)` adds its windows with `lo..=hi`, the target range's windows
/// there, held. The target table is write-held by this cpu. The transition is one share directory step.
pub proof fn share_4k_directory_step_from_k(
    pre: &KernelK, mid: &KernelK, post: &KernelK, pre_lctx: &LocalContext, lctx: &LocalContext, cpu_id: CpuId, progress_thread: RwLockThreadPtr,
    quota_thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, pagetable_ptr: RwLockPageTableRoot,
    transfer_source: Option<RwLockContainerPtr>, pg_ptr: PagePtr, level: MissingPageTableLevel, l4i: L4Index, l3i: L3Index, lo: L2Index, hi: L2Index,
)
    requires
        pre.inv(),
        typed_lock_maps_aligned(pre, pre_lctx),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_map_contains_mode(pre_lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(progress_thread),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.thrd_mp.dom().contains(progress_thread),
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), progress_thread, TypedLockMode::Write),
        pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view() is Some && pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0 is Share4k,
        pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin matches Share4kOrigin::IpcPages { peer }
            ==> pre.thrd_mp.spec_index(peer).view().state is IPC_TRANSIT && pre.thrd_mp.spec_index(peer).view().state->IPC_TRANSIT_partner == progress_thread,
        pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_shared < pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_source_range.len,
        share_4k_objects_k(*pre, cpu_id).target == prc_ptr && share_4k_objects_k(*pre, cpu_id).quota_thread == quota_thrd_ptr,
        share_4k_objects_k(*pre, cpu_id).target_container == ctn_ptr && share_4k_objects_k(*pre, cpu_id).transfer_source == transfer_source,
        transfer_source is None ==> pre.thrd_mp.spec_index(quota_thrd_ptr).view().owning_container == ctn_ptr,
        pre.thrd_mp.dom().contains(share_4k_objects_k(*pre, cpu_id).source_thread),
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), share_4k_objects_k(*pre, cpu_id).source_thread, TypedLockMode::Write),
        pre.thrd_mp.dom().contains(quota_thrd_ptr),
        typed_lock_map_contains_mode(pre_lctx.thread_lock_map(), quota_thrd_ptr, TypedLockMode::Write),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_container == ctn_ptr,
        transfer_source matches Some(source) ==> pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent == Some(source),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie && pre.prc_mp.spec_index(prc_ptr).view().pagetable == pagetable_ptr,
        pre_lctx.cpu_id() == cpu_id && typed_lock_map_contains_mode(pre_lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        transfer_source matches Some(source) ==> typed_lock_map_contains_mode(pre_lctx.container_lock_map(), source, TypedLockMode::Write) && typed_lock_map_contains_mode(pre_lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        !(pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is IpcPages || pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_origin is ShareCaller4k) ==> pre.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k > 1,
        kernel_thread_quota_4k_changed(pre, mid, quota_thrd_ptr, -1),
        mid.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress == pre.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress,
        transfer_source is None ==> {
            &&& typed_lock_maps_aligned(mid, lctx)
            &&& pre.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id())
            &&& pre.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id())
            &&& typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), quota_thrd_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read) || typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write)
            &&& *mid == (KernelK { pt_mp: mid.pt_mp, pt_lower: mid.pt_lower, pg_arr: mid.pg_arr, thrd_mp: mid.thrd_mp, ..*pre })
            &&& mid.thrd_mp.unchanged_except(&pre.thrd_mp, quota_thrd_ptr)
            &&& mid.thrd_mp.spec_index(quota_thrd_ptr).view() == (Thread {
                quota_4k: mid.thrd_mp.spec_index(quota_thrd_ptr).view().quota_4k, temp_alloc_cache_4k: mid.thrd_mp.spec_index(quota_thrd_ptr).view().temp_alloc_cache_4k,
                syscall_progress: mid.thrd_mp.spec_index(quota_thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(quota_thrd_ptr).view()
            })
            &&& mid.thrd_mp.spec_index(quota_thrd_ptr).being_killed() == pre.thrd_mp.spec_index(quota_thrd_ptr).being_killed()
            &&& pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pagetable == pagetable_ptr
            &&& mid.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr)
            &&& mid.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, mid.pt_lower.view().spec_index(pagetable_ptr))
            &&& mid.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts()
            &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k()
            &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m()
            &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g()
        },
        transfer_source matches Some(source) ==> {
            &&& pre.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id())
            &&& mid.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id())
            &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), quota_thrd_ptr, TypedLockMode::Write)
            &&& *mid == (KernelK { pg_arr: mid.pg_arr, ctn_mp: mid.ctn_mp, thrd_mp: mid.thrd_mp, pt_mp: mid.pt_mp, pt_lower: mid.pt_lower, ..*pre })
            &&& source != ctn_ptr
            &&& pre.ctn_mp.dom().contains(source)
            &&& pre.ctn_mp.spec_index(source).view().owned_pages.view().contains(pg_ptr)
            &&& mid.ctn_mp.dom() == pre.ctn_mp.dom()
            &&& forall|c: RwLockContainerPtr| #![trigger mid.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) ==> {
                &&& mid.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
                &&& mid.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
                &&& mid.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
                &&& mid.ctn_mp.spec_index(c).lock_process_owner_u() == pre.ctn_mp.spec_index(c).lock_process_owner_u()
                &&& mid.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
                &&& mid.ctn_mp.spec_index(c).view() == (Container { owned_pages: mid.ctn_mp.spec_index(c).view().owned_pages, ..pre.ctn_mp.spec_index(c).view() })
                &&& mid.ctn_mp.spec_index(c).view().owned_pages.view() == if c == source { pre.ctn_mp.spec_index(c).view().owned_pages.view().remove(pg_ptr) }
                    else if c == ctn_ptr { pre.ctn_mp.spec_index(c).view().owned_pages.view().insert(pg_ptr) } else { pre.ctn_mp.spec_index(c).view().owned_pages.view() }
            }
            &&& mid.thrd_mp.unchanged_except(&pre.thrd_mp, quota_thrd_ptr)
            &&& mid.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr)
            &&& mid.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, mid.pt_lower.view().spec_index(pagetable_ptr))
            &&& mid.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts()
            &&& pre.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id())
            &&& mid.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id())
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write)
            &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k()
            &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m()
            &&& whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g()
        },
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*mid }),
        post.thrd_mp.unchanged_except(&mid.thrd_mp, progress_thread),
        post.thrd_mp.spec_index(progress_thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(progress_thread).view().syscall_progress, ..mid.thrd_mp.spec_index(progress_thread).view() }),
        post.thrd_mp.spec_index(progress_thread).locking_thread() == mid.thrd_mp.spec_index(progress_thread).locking_thread(),
        post.thrd_mp.spec_index(progress_thread).being_killed() == mid.thrd_mp.spec_index(progress_thread).being_killed(),
        post.thrd_mp.spec_index(progress_thread).view().syscall_progress.view() == share_4k_progress_after_directory(pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view(), level),
        pre.pt_mp.spec_index(pagetable_ptr).view().higher.proc_ptr == prc_ptr,
        mid.pt_mp.spec_index(pagetable_ptr).locking_thread() == pre.pt_mp.spec_index(pagetable_ptr).locking_thread(),
        KERNEL_MEM_END_L4INDEX <= l4i && pei_valid(l4i) && pei_valid(l3i),
        level is L3 ==> whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks == Map::new(
            whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks.dom() + Set::<usize>::range(0, 512).map_by(|i: usize| WindowVa { va: spec_index2va((l4i, l3i, i, 0usize)) }, |w: WindowVa| spec_v2l2index(w.va)),
            |w: WindowVa| if whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks.dom().contains(w) { whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks[w] }
                else if lo <= spec_v2l2index(w.va) <= hi { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked }),
        level is L3 ==> !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks.dom().contains(WindowVa { va: spec_index2va((l4i, l3i, 0usize, 0usize)) }),
        level is L3 ==> forall|w: WindowVa| #![trigger va_range_2m_windows(pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_target_range).contains(w)]
            w.wf() && spec_v2l4index(w.va) == l4i && spec_v2l3index(w.va) == l3i
                ==> va_range_2m_windows(pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_target_range).contains(w) == (lo <= spec_v2l2index(w.va) <= hi),
        !(level is L3) ==> whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks,
    ensures
        share_4k_directory_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        share_4k_directory_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), cpu_id),
        share_4k_objects_k(*post, cpu_id) == share_4k_objects_k(*pre, cpu_id),
{
    reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_pre_at); reveal(share_4k_directory_at); reveal(kernel_thread_quota_4k_changed);
    broadcast use spec_index2va_2m_valid, Set::lemma_map_by_contains;
    match transfer_source {
        Some(source) => { kernel_thread_quota_and_page_owner_changed_implies_u_step(pre, mid, lctx, quota_thrd_ptr, source, ctn_ptr, pg_ptr, pagetable_ptr); },
        None => {
            if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write) {
                kernel_thread_quota_4k_and_progress_changed_implies_u_step(pre, mid, lctx, cpu_id, quota_thrd_ptr, prc_ptr, pagetable_ptr);
            } else {
                kernel_thread_quota_4k_and_progress_changed_pagetable_rlocked_implies_u_step(pre, mid, lctx, cpu_id, quota_thrd_ptr, prc_ptr, pagetable_ptr);
            }
        },
    }
    kernel_thread_syscall_progress_changed_implies_u_step(mid, post, progress_thread);
    share_4k_write_held_implies_share_4k_locked_and_objects_projected(pre, pre_lctx, cpu_id);
    process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, prc_ptr); kernel_process_projection_at(pre, prc_ptr);
    if level is L3 {
        let old_windows = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks;
        let range = pre.thrd_mp.spec_index(progress_thread).view().syscall_progress.view()->Some_0->Share4k_target_range;
        assert(whole_pagetable(mid.pt_mp, mid.pt_lower.view(), pagetable_ptr).lower.pagetable_window_locks =~= pagetable_window_locks_after_new_l2_page(old_windows, l4i, l3i, range, cpu_id));
    }
    pre.pt_mp.typed_lock_map_aligned_write_at(pre_lctx.pagetable_lock_map(), pre_lctx.thread_id(), pagetable_ptr);
    kernel_thread_projection_at(pre, quota_thrd_ptr); kernel_thread_projection_at(pre, progress_thread);
    reveal(share_4k_objects_k);
}
} // verus!
