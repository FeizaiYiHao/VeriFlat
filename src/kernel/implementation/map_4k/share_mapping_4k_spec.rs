use vstd::prelude::*;
use crate::*;
use super::mmap_4k_build_structure::MissingPageTableLevel;
use super::mmap_4k_build_structure_spec::*;

verus! {
/// Sharing a leaf advances share progress to the next page of the recorded ranges, before any of its directories.
pub open spec fn share_4k_progress_after_leaf(progress: Option<SyscallProgress>) -> Option<SyscallProgress> {
    match progress {
        Some(SyscallProgress::Share4k { source_range, target_range, shared, directory: _, origin }) =>
            Some(SyscallProgress::Share4k { source_range, target_range, shared: (shared + 1) as usize, directory: Mmap4kDirectory::None, origin }),
        _ => progress,
    }
}

/// Installing a target directory records its level in share progress and leaves other progress unchanged.
pub open spec fn share_4k_progress_after_directory(progress: Option<SyscallProgress>, level: MissingPageTableLevel) -> Option<SyscallProgress> {
    match progress {
        Some(SyscallProgress::Share4k { source_range, target_range, shared, directory: _, origin }) =>
            Some(SyscallProgress::Share4k { source_range, target_range, shared, directory: mmap_4k_installed_directory(level), origin }),
        _ => progress,
    }
}

/// `progress_thread` records a share and the write-locked quota thread has quota for one directory page.
#[verifier::opaque]
pub open spec fn share_4k_directory_pre_at(old_u: KernelU, progress_thread: RwLockThreadPtr, quota_thread: RwLockThreadPtr) -> bool {
    &&& old_u.thread_map.dom().contains(progress_thread)
    &&& old_u.thread_map[progress_thread].syscall_progress is Some
    &&& old_u.thread_map[progress_thread].syscall_progress->Some_0 is Share4k
    &&& old_u.thread_map.dom().contains(quota_thread)
    &&& old_u.thread_map[quota_thread].lock_state is WriteLocked
    &&& old_u.thread_map[quota_thread].quota_4k > 0
}

/// Allocating one target directory consumes one quota-thread quota and records its level in `progress_thread`'s share; a child
/// container may receive its backing page. A new L2 page adds its windows to the target table, those of the target range held.
#[verifier::opaque]
pub open spec fn share_4k_directory_at(
    pre: KernelU, post: KernelU, progress_thread: RwLockThreadPtr, quota_thread: RwLockThreadPtr, target: RwLockProcessPtr, target_container: RwLockContainerPtr,
    source: Option<RwLockContainerPtr>, cpu_id: CpuId,
) -> bool {
    let progress = pre.thread_map[progress_thread].syscall_progress->Some_0;
    let dir = post.thread_map[progress_thread].syscall_progress->Some_0->Share4k_directory;
    let new_progress = SyscallProgress::Share4k {
        source_range: progress->Share4k_source_range, target_range: progress->Share4k_target_range, shared: progress->Share4k_shared, directory: dir, origin: progress->Share4k_origin,
    };
    let funded = pre.thread_map.insert(quota_thread, ThreadU { quota_4k: (pre.thread_map[quota_thread].quota_4k - 1) as usize, ..pre.thread_map[quota_thread] });
    let process = pre.process_map[target];
    let table = process.pagetable->Some_0;
    let old_windows = table.pagetable_window_locks;
    let new_windows = post.process_map[target].pagetable->Some_0.pagetable_window_locks;
    let containers = match source {
        None => pre.container_map,
        Some(parent) => pre.container_map.insert(parent, ContainerU { owned_pages: post.container_map[parent].owned_pages, ..pre.container_map[parent] })
            .insert(target_container, ContainerU { owned_pages: post.container_map[target_container].owned_pages, ..pre.container_map[target_container] }),
    };
    &&& source matches Some(parent) ==> {
        let moved = pre.container_map[parent].owned_pages.difference(post.container_map[parent].owned_pages);
        &&& parent != target_container
        &&& pre.container_map.dom().contains(parent)
        &&& pre.container_map.dom().contains(target_container)
        &&& moved.len() == 1
        &&& post.container_map[parent].owned_pages.subset_of(pre.container_map[parent].owned_pages)
        &&& post.container_map[target_container].owned_pages == pre.container_map[target_container].owned_pages.union(moved)
    }
    &&& !(dir is None)
    &&& dir is L3 ==> !new_windows.dom().subset_of(old_windows.dom())
    &&& dir is L3 ==> forall|w: WindowVa| #![trigger new_windows.dom().contains(w)] new_windows.dom().contains(w) && !old_windows.dom().contains(w)
        ==> new_windows == pagetable_window_locks_after_new_l2_page(old_windows, spec_v2l4index(w.va), spec_v2l3index(w.va), progress->Share4k_target_range, cpu_id)
    &&& !(dir is L3) ==> new_windows == old_windows
    &&& post == (KernelU {
        thread_map: funded.insert(progress_thread, ThreadU { syscall_progress: Some(new_progress), ..funded[progress_thread] }),
        container_map: containers,
        process_map: pre.process_map.insert(target, ProcessU { pagetable: Some(PageTableU { pagetable_window_locks: new_windows, ..table }), ..process }),
        ..pre
    })
}

/// The next recorded source page of `progress_thread`'s share is mapped and the next recorded target
/// address is free while both page tables are read- or write-locked.
#[verifier::opaque]
pub open spec fn share_4k_leaf_pre_at(old_u: KernelU, progress_thread: RwLockThreadPtr, source: RwLockProcessPtr, target: RwLockProcessPtr) -> bool {
    let progress = old_u.thread_map[progress_thread].syscall_progress->Some_0;
    let shared = progress->Share4k_shared;
    let source_table = old_u.process_map[source].pagetable->Some_0;
    let target_table = old_u.process_map[target].pagetable->Some_0;
    &&& old_u.thread_map.dom().contains(progress_thread)
    &&& old_u.thread_map[progress_thread].syscall_progress is Some
    &&& progress is Share4k
    &&& shared < progress->Share4k_source_range.len
    &&& shared < progress->Share4k_target_range.len
    &&& source != target
    &&& old_u.process_map.dom().contains(source)
    &&& old_u.process_map.dom().contains(target)
    &&& old_u.process_map[source].pagetable is Some
    &&& old_u.process_map[target].pagetable is Some
    &&& (source_table.lock_state is ReadLocked || source_table.lock_state is WriteLocked)
    &&& (target_table.lock_state is ReadLocked || target_table.lock_state is WriteLocked)
    &&& source_table.mapping_4k.dom().contains(progress->Share4k_source_range.view()[shared as int])
    &&& !target_table.mapping_4k.dom().contains(progress->Share4k_target_range.view()[shared as int])
}

/// Copying the recorded source entry into the target mapping advances share progress.
#[verifier::opaque]
pub open spec fn share_4k_leaf_at(old_u: KernelU, new_u: KernelU, progress_thread: RwLockThreadPtr, source: RwLockProcessPtr, target: RwLockProcessPtr) -> bool {
    let thread = old_u.thread_map[progress_thread];
    let progress = thread.syscall_progress->Some_0;
    let shared = progress->Share4k_shared as int;
    let process = old_u.process_map[target];
    let target_table = process.pagetable->Some_0;
    let entry = old_u.process_map[source].pagetable->Some_0.mapping_4k[progress->Share4k_source_range.view()[shared]];
    new_u == (KernelU {
        thread_map: old_u.thread_map.insert(progress_thread, ThreadU { syscall_progress: share_4k_progress_after_leaf(thread.syscall_progress), ..thread }),
        process_map: old_u.process_map.insert(target, ProcessU { pagetable: Some(PageTableU { mapping_4k: target_table.mapping_4k.insert(progress->Share4k_target_range.view()[shared], entry), ..target_table }), ..process }),
        ..old_u
    })
}

/// A directory step runs before the next recorded page is shared, while this cpu write-holds the target page table and
/// the quota thread can pay for one target directory page; outside an IPC or caller share it keeps one quota for the leaf
/// of the next recorded page. The target process belongs to the target container. Without a transfer source, the quota
/// thread belongs to the target container. With a transfer source, the target container is a child of the source and both
/// are write-locked.
#[verifier::opaque]
pub open spec fn share_4k_directory_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let caller = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let progress = old_u.thread_map[caller].syscall_progress->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    let target = old_u.process_map[objects.target];
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_shared < progress->Share4k_source_range.len
    &&& share_4k_directory_pre_at(old_u, caller, objects.quota_thread)
    &&& !(progress->Share4k_origin is IpcPages || progress->Share4k_origin is ShareCaller4k) ==> old_u.thread_map[objects.quota_thread].quota_4k > 1
    &&& old_u.process_map.dom().contains(objects.target)
    &&& target.pagetable is Some
    &&& target.pagetable->Some_0.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& target.owning_container == objects.target_container
    &&& objects.transfer_source is None ==> old_u.thread_map[objects.quota_thread].owning_container == objects.target_container
    &&& objects.transfer_source matches Some(source) ==> {
        &&& old_u.container_map.dom().contains(source)
        &&& old_u.container_map[source].lock_state is WriteLocked
        &&& old_u.container_map.dom().contains(objects.target_container)
        &&& old_u.container_map[objects.target_container].lock_state is WriteLocked
        &&& old_u.container_map[objects.target_container].parent == Some(source)
    }
}

/// Allocating one target directory consumes one quota-thread quota and records its level in the caller's share; a child
/// container may receive its backing page, and a new L2 page adds its windows to the target table.
#[verifier::opaque]
pub open spec fn share_4k_directory_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let caller = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    share_4k_directory_at(old_u, new_u, caller, objects.quota_thread, objects.target, objects.target_container, objects.transfer_source, cpu_id)
}

/// A leaf step shares the next recorded source page into the next recorded target address of a
/// process of the target container. With a transfer source, the target container is its child. IPC and a caller
/// share copy under this cpu's read hold of the target table, the other origins under its write hold.
#[verifier::opaque]
pub open spec fn share_4k_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let caller = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    let target_lock = old_u.process_map[objects.target].pagetable->Some_0.lock_state;
    let origin = old_u.thread_map[caller].syscall_progress->Some_0->Share4k_origin;
    &&& share_4k_locked(old_u, cpu_id)
    &&& share_4k_leaf_pre_at(old_u, caller, old_u.thread_map[objects.source_thread].owning_proc, objects.target)
    &&& origin is IpcPages || origin is ShareCaller4k ==> target_lock.read_held_by(cpu_id)
    &&& !(origin is IpcPages || origin is ShareCaller4k) ==> target_lock == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.process_map[objects.target].owning_container == objects.target_container
    &&& objects.transfer_source matches Some(source)
        ==> old_u.container_map.dom().contains(objects.target_container) && old_u.container_map[objects.target_container].parent == Some(source)
}

/// A leaf step copies the recorded source entry into the target mapping and advances share progress.
#[verifier::opaque]
pub open spec fn share_4k_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let caller = old_u.cpu_array[cpu_id as int].current_thread->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    share_4k_leaf_at(old_u, new_u, caller, old_u.thread_map[objects.source_thread].owning_proc, objects.target)
}

/// A step inside a share range installs one target directory page or shares one leaf.
#[verifier::opaque]
pub open spec fn share_4k_range_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| share_4k_directory_step_pre(step.old_u, cpu_id) && share_4k_directory_step(step.old_u, step.new_u, cpu_id)
    ||| share_4k_leaf_step_pre(step.old_u, cpu_id) && share_4k_leaf_step(step.old_u, step.new_u, cpu_id)
}
}
