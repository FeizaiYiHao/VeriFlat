#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

verus! {
/// Changing the lock mode of the thread `locked`, the lock mode and 2M window locks of the page table `table` of the live process
/// `prc_ptr` with its mappings kept, and the progress of another thread `thread` changes in the complete projection only that thread's
/// lock mode, that table's lock mode and window locks, and `thread`'s progress.
pub proof fn kernel_thread_and_pagetable_lock_modes_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, locked: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, table: RwLockPageTableRoot, thread: RwLockThreadPtr,
)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pagetable == table,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, table),
        post.pt_lower.view() == pre.pt_lower.view().insert(table, post.pt_lower.view().spec_index(table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).mapping_1g(),
        post.pt_mp.spec_index(table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(table).view().higher.pci.mapping_counts(),
        locked != thread,
        pre.thrd_mp.dom().contains(locked),
        pre.thrd_mp.dom().contains(thread),
        post.thrd_mp.dom() == pre.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) && t != locked && t != thread ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t),
        post.thrd_mp.spec_index(locked).view() == pre.thrd_mp.spec_index(locked).view(),
        post.thrd_mp.spec_index(locked).being_killed() == pre.thrd_mp.spec_index(locked).being_killed(),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let t = a.process_map[prc_ptr].pagetable->Some_0;
            &&& a.thread_map.dom().contains(locked) && a.thread_map.dom().contains(thread)
            &&& a.thread_map[locked].lock_state == pre.thrd_mp.spec_index(locked).lock_state_u()
            &&& a.thread_map[thread].syscall_progress == pre.thrd_mp.spec_index(thread).view().syscall_progress.view()
            &&& a.process_map.dom().contains(prc_ptr) && a.process_map[prc_ptr].pagetable is Some
            &&& t.lock_state == pre.pt_mp.spec_index(table).lock_state_u()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thread_map: a.thread_map.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thread_map[thread] })
                    .insert(locked, ThreadU { lock_state: post.thrd_mp.spec_index(locked).lock_state_u(), ..a.thread_map[locked] }),
                process_map: a.process_map.insert(prc_ptr, ProcessU {
                    pagetable: Some(PageTableU { lock_state: post.pt_mp.spec_index(table).lock_state_u(),
                        pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pagetable_window_locks, ..t }), ..a.process_map[prc_ptr]
                }),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let t = a.process_map[prc_ptr].pagetable->Some_0;
    kernel_thread_projection_at(pre, locked); kernel_thread_projection_at(pre, thread);
    assert_maps_equal!(b.thread_map, a.thread_map.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thread_map[thread] })
        .insert(locked, ThreadU { lock_state: post.thrd_mp.spec_index(locked).lock_state_u(), ..a.thread_map[locked] }), p => {
        if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); kernel_thread_projection_at(post, p); }
    });
    process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); kernel_pagetable_mappings_projection_at(pre, prc_ptr);
    assert_maps_equal!(b.process_map, a.process_map.insert(prc_ptr, ProcessU {
        pagetable: Some(PageTableU { lock_state: post.pt_mp.spec_index(table).lock_state_u(), pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pagetable_window_locks, ..t }),
        ..a.process_map[prc_ptr]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p); } reveal(process_pagetable_wf);
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}
} // verus!
