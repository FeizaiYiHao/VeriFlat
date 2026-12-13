use vstd::prelude::*;
use crate::*;
use super::mmap_4k_build_structure::MissingPageTableLevel;
use super::mmap_4k_build_structure_spec::*;

verus! {
/// Sharing a leaf advances share progress to the next page of the recorded ranges, before any of its directories.
pub open spec fn share_4k_progress_after_leaf(progress: Option<SyscallProgress>) -> Option<SyscallProgress> {
    match progress {
        Some(SyscallProgress::Share4k { source_range, target_range, shared, directory: _, origin }) =>
            Some(SyscallProgress::Share4k { source_range, target_range, shared: (shared + 1) as usize, directory: Map4kDirectory::None, origin }),
        _ => progress,
    }
}

/// Installing a target directory records its level in share progress and leaves other progress unchanged.
pub open spec fn share_4k_progress_after_directory(progress: Option<SyscallProgress>, level: MissingPageTableLevel) -> Option<SyscallProgress> {
    match progress {
        Some(SyscallProgress::Share4k { source_range, target_range, shared, directory: _, origin }) =>
            Some(SyscallProgress::Share4k { source_range, target_range, shared, directory: map_4k_installed_directory(level), origin }),
        _ => progress,
    }
}

/// `progress_thrd_ptr` records a share and the write-locked quota thread has quota for one directory page.
#[verifier::opaque]
pub open spec fn share_4k_directory_pre_at(old_u: KernelU, progress_thrd_ptr: RwLockThreadPtr, quota_thrd_ptr: RwLockThreadPtr) -> bool {
    &&& old_u.thrd_mp.dom().contains(progress_thrd_ptr)
    &&& old_u.thrd_mp.spec_index(progress_thrd_ptr).syscall_progress is Some
    &&& old_u.thrd_mp.spec_index(progress_thrd_ptr).syscall_progress->Some_0 is Share4k
    &&& old_u.thrd_mp.dom().contains(quota_thrd_ptr)
    &&& old_u.thrd_mp.spec_index(quota_thrd_ptr).lock_state is WriteLocked
    &&& old_u.thrd_mp.spec_index(quota_thrd_ptr).quota_4k > 0
}

/// Allocating one target directory consumes one quota-thread quota and records its level in `progress_thrd_ptr`'s share; a child
/// container may receive its backing page. A new L2 page adds its windows to the target table, those of the target range held.
#[verifier::opaque]
pub open spec fn share_4k_directory_at(
    old_u: KernelU, new_u: KernelU, progress_thrd_ptr: RwLockThreadPtr, quota_thrd_ptr: RwLockThreadPtr, target_prc_ptr: RwLockProcessPtr, target_ctn_ptr: RwLockContainerPtr,
    source_ctn_ptr: Option<RwLockContainerPtr>, thread_id: LockThreadId,
) -> bool {
    let progress = old_u.thrd_mp.spec_index(progress_thrd_ptr).syscall_progress->Some_0;
    let dir = new_u.thrd_mp.spec_index(progress_thrd_ptr).syscall_progress->Some_0->Share4k_directory;
    let new_progress = SyscallProgress::Share4k {
        source_range: progress->Share4k_source_range, target_range: progress->Share4k_target_range, shared: progress->Share4k_shared, directory: dir, origin: progress->Share4k_origin,
    };
    let funded = old_u.thrd_mp.insert(quota_thrd_ptr, ThreadU { quota_4k: (old_u.thrd_mp.spec_index(quota_thrd_ptr).quota_4k - 1) as usize, ..old_u.thrd_mp.spec_index(quota_thrd_ptr) });
    let process = old_u.prc_mp.spec_index(target_prc_ptr);
    let pagetable = process.pt->Some_0;
    let old_windows = pagetable.pt_window_locks;
    let new_windows = new_u.prc_mp.spec_index(target_prc_ptr).pt->Some_0.pt_window_locks;
    let containers = match source_ctn_ptr {
        None => old_u.ctn_mp,
        Some(parent_ctn_ptr) => old_u.ctn_mp.insert(parent_ctn_ptr, ContainerU { owned_pgs: new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs, ..old_u.ctn_mp.spec_index(parent_ctn_ptr) })
            .insert(target_ctn_ptr, ContainerU { owned_pgs: new_u.ctn_mp.spec_index(target_ctn_ptr).owned_pgs, ..old_u.ctn_mp.spec_index(target_ctn_ptr) }),
    };
    &&& source_ctn_ptr matches Some(parent_ctn_ptr) ==> {
        let moved = old_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs.difference(new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs);
        &&& parent_ctn_ptr != target_ctn_ptr
        &&& old_u.ctn_mp.dom().contains(parent_ctn_ptr)
        &&& old_u.ctn_mp.dom().contains(target_ctn_ptr)
        &&& moved.len() == 1
        &&& new_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs.subset_of(old_u.ctn_mp.spec_index(parent_ctn_ptr).owned_pgs)
        &&& new_u.ctn_mp.spec_index(target_ctn_ptr).owned_pgs == old_u.ctn_mp.spec_index(target_ctn_ptr).owned_pgs.union(moved)
    }
    &&& !(dir is None)
    &&& dir is L3 ==> !new_windows.dom().subset_of(old_windows.dom())
    &&& dir is L3 ==> forall|w: WindowVa| #![trigger new_windows.dom().contains(w)] new_windows.dom().contains(w) && !old_windows.dom().contains(w)
        ==> new_windows == pagetable_window_locks_after_new_l2_page(old_windows, w.l4i(), w.l3i(), progress->Share4k_target_range, thread_id)
    &&& !(dir is L3) ==> new_windows == old_windows
    &&& new_u == (KernelU {
        thrd_mp: funded.insert(progress_thrd_ptr, ThreadU { syscall_progress: Some(new_progress), ..funded.spec_index(progress_thrd_ptr) }),
        ctn_mp: containers,
        prc_mp: old_u.prc_mp.insert(target_prc_ptr, ProcessU { pt: Some(PageTableU { pt_window_locks: new_windows, ..pagetable }), ..process }),
        ..old_u
    })
}

/// The next recorded source page of `progress_thrd_ptr`'s share is mapped and the next recorded target
/// address is free while both page tables are read- or write-locked.
#[verifier::opaque]
pub open spec fn share_4k_leaf_pre_at(old_u: KernelU, progress_thrd_ptr: RwLockThreadPtr, source_prc_ptr: RwLockProcessPtr, target_prc_ptr: RwLockProcessPtr) -> bool {
    let progress = old_u.thrd_mp.spec_index(progress_thrd_ptr).syscall_progress->Some_0;
    let shared = progress->Share4k_shared;
    let source_pagetable = old_u.prc_mp.spec_index(source_prc_ptr).pt->Some_0;
    let target_pagetable = old_u.prc_mp.spec_index(target_prc_ptr).pt->Some_0;
    &&& old_u.thrd_mp.dom().contains(progress_thrd_ptr)
    &&& old_u.thrd_mp.spec_index(progress_thrd_ptr).syscall_progress is Some
    &&& progress is Share4k
    &&& shared < progress->Share4k_source_range.len
    &&& shared < progress->Share4k_target_range.len
    &&& source_prc_ptr != target_prc_ptr
    &&& old_u.prc_mp.dom().contains(source_prc_ptr)
    &&& old_u.prc_mp.dom().contains(target_prc_ptr)
    &&& old_u.prc_mp.spec_index(source_prc_ptr).pt is Some
    &&& old_u.prc_mp.spec_index(target_prc_ptr).pt is Some
    &&& (source_pagetable.lock_state is ReadLocked || source_pagetable.lock_state is WriteLocked)
    &&& (target_pagetable.lock_state is ReadLocked || target_pagetable.lock_state is WriteLocked)
    &&& source_pagetable.mapping_4k.dom().contains(progress->Share4k_source_range.view().spec_index(shared as int))
    &&& !target_pagetable.mapping_4k.dom().contains(progress->Share4k_target_range.view().spec_index(shared as int))
}

/// Copying the recorded source entry into the target mapping advances share progress.
#[verifier::opaque]
pub open spec fn share_4k_leaf_at(old_u: KernelU, new_u: KernelU, progress_thrd_ptr: RwLockThreadPtr, source_prc_ptr: RwLockProcessPtr, target_prc_ptr: RwLockProcessPtr) -> bool {
    let thread = old_u.thrd_mp.spec_index(progress_thrd_ptr);
    let progress = thread.syscall_progress->Some_0;
    let shared = progress->Share4k_shared as int;
    let process = old_u.prc_mp.spec_index(target_prc_ptr);
    let target_pagetable = process.pt->Some_0;
    let entry = old_u.prc_mp.spec_index(source_prc_ptr).pt->Some_0.mapping_4k.spec_index(progress->Share4k_source_range.view().spec_index(shared));
    new_u == (KernelU {
        thrd_mp: old_u.thrd_mp.insert(progress_thrd_ptr, ThreadU { syscall_progress: share_4k_progress_after_leaf(thread.syscall_progress), ..thread }),
        prc_mp: old_u.prc_mp.insert(target_prc_ptr, ProcessU { pt: Some(PageTableU { mapping_4k: target_pagetable.mapping_4k.insert(progress->Share4k_target_range.view().spec_index(shared), entry), ..target_pagetable }), ..process }),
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
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let progress = old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    let target_process = old_u.prc_mp.spec_index(objects.target);
    &&& share_4k_locked(old_u, cpu_id)
    &&& progress->Share4k_shared < progress->Share4k_source_range.len
    &&& share_4k_directory_pre_at(old_u, thrd_ptr, objects.quota_thrd)
    &&& !(progress->Share4k_origin is IpcPages || progress->Share4k_origin is ShareCaller4k) ==> old_u.thrd_mp.spec_index(objects.quota_thrd).quota_4k > 1
    &&& old_u.prc_mp.dom().contains(objects.target)
    &&& target_process.pt is Some
    &&& target_process.pt->Some_0.lock_state == (LockStateU::WriteLocked { writer: cpu_id })
    &&& target_process.owning_ctn == objects.target_ctn
    &&& objects.transfer_source is None ==> old_u.thrd_mp.spec_index(objects.quota_thrd).owning_ctn == objects.target_ctn
    &&& objects.transfer_source matches Some(source_ctn_ptr) ==> {
        &&& old_u.ctn_mp.dom().contains(source_ctn_ptr)
        &&& old_u.ctn_mp.spec_index(source_ctn_ptr).lock_state is WriteLocked
        &&& old_u.ctn_mp.dom().contains(objects.target_ctn)
        &&& old_u.ctn_mp.spec_index(objects.target_ctn).lock_state is WriteLocked
        &&& old_u.ctn_mp.spec_index(objects.target_ctn).parent == Some(source_ctn_ptr)
    }
}

/// Allocating one target directory consumes one quota-thread quota and records its level in the running thread's share; a child
/// container may receive its backing page, and a new L2 page adds its windows to the target table.
#[verifier::opaque]
pub open spec fn share_4k_directory_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    share_4k_directory_at(old_u, new_u, thrd_ptr, objects.quota_thrd, objects.target, objects.target_ctn, objects.transfer_source, cpu_id)
}

/// A leaf step shares the next recorded source page into the next recorded target address of a
/// process of the target container. With a transfer source, the target container is its child. IPC and a caller
/// share copy under this cpu's read hold of the target table, the other origins under its write hold.
#[verifier::opaque]
pub open spec fn share_4k_leaf_step_pre(old_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    let target_lock = old_u.prc_mp.spec_index(objects.target).pt->Some_0.lock_state;
    let origin = old_u.thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0->Share4k_origin;
    &&& share_4k_locked(old_u, cpu_id)
    &&& share_4k_leaf_pre_at(old_u, thrd_ptr, old_u.thrd_mp.spec_index(objects.source_thrd).owning_prc, objects.target)
    &&& origin is IpcPages || origin is ShareCaller4k ==> target_lock.read_held_by(cpu_id)
    &&& !(origin is IpcPages || origin is ShareCaller4k) ==> target_lock == (LockStateU::WriteLocked { writer: cpu_id })
    &&& old_u.prc_mp.spec_index(objects.target).owning_ctn == objects.target_ctn
    &&& objects.transfer_source matches Some(source_ctn_ptr)
        ==> old_u.ctn_mp.dom().contains(objects.target_ctn) && old_u.ctn_mp.spec_index(objects.target_ctn).parent == Some(source_ctn_ptr)
}

/// A leaf step copies the recorded source entry into the target mapping and advances share progress.
#[verifier::opaque]
pub open spec fn share_4k_leaf_step(old_u: KernelU, new_u: KernelU, cpu_id: CpuId) -> bool {
    let thrd_ptr = old_u.cpu_arr.spec_index(cpu_id as int).current_thrd->Some_0;
    let objects = share_4k_objects(old_u, cpu_id);
    share_4k_leaf_at(old_u, new_u, thrd_ptr, old_u.thrd_mp.spec_index(objects.source_thrd).owning_prc, objects.target)
}

/// A step inside a share range installs one target directory page or shares one leaf.
#[verifier::opaque]
pub open spec fn share_4k_middle_step(step: KernelStep, cpu_id: CpuId) -> bool {
    ||| share_4k_directory_step_pre(step.old_u, cpu_id) && share_4k_directory_step(step.old_u, step.new_u, cpu_id)
    ||| share_4k_leaf_step_pre(step.old_u, cpu_id) && share_4k_leaf_step(step.old_u, step.new_u, cpu_id)
}
}
