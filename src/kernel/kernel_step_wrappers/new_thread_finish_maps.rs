//! Per-key and per-map K->U lemmas of the new-thread exit steps.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;

verus! {
/// Thread publication projects the new thread to its initial unlocked scheduled state.
pub proof fn kernel_new_thread_fields_implies_u_new_thread_entry(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, edp_ptr: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
)
    requires
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, staging_progress),
        post.thrd_mp.spec_index(new_thrd_ptr).locking_thread() is None,
    ensures
        kernel_k_to_kernel_u(*post).thrd_mp.spec_index(new_thrd_ptr) == (ThreadU {
            lock_state: LockStateU::Unlocked, state: ThreadState::SCHEDULED { cpu_id }, caller: None, callee: None, owning_ctn: ctn_ptr,
            owning_prc: prc_ptr, last_cpu: cpu_id, quota_4k: 0, quota_2m: 0, quota_1g: 0,
            edp_descriptors: Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { edp_ptr } else { None }),
            blocking_edp_ptr: None, ipc_payload: IpcPayload::Empty, pager_edp_idx: None, pending_ret: None, regs: initial_regs,
            fp: if uses_fp { Some(fp_init_state()) } else { None }, syscall_progress: None, being_killed: false,
        }),
{
    reveal(kernel_new_thread_fields); kernel_thread_projection_at(post, new_thrd_ptr);
    assert_seqs_equal!(kernel_k_to_kernel_u(*post).thrd_mp.spec_index(new_thrd_ptr).edp_descriptors == Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { edp_ptr } else { None }));
}

/// Read-mode new-container finish projects to the child root process recording the new thread, with the child and the parent
/// process and the child's page table unlocked and the parent's page table released to `lock`, its remaining hold; both page
/// tables take their window lock states from `post`.
pub proof fn kernel_new_thread_fields_and_parent_unlocks_source_runlocked_implies_u_process_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId,
    new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool, edp_ptr: Option<RwLockEndpointPtr>, source: RwLockProcessPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr is None,
        source != prc_ptr && pre.prc_mp.dom().contains(source) && !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        kernel_new_thread_fields(pre, post, prc_ptr, thrd_ptr, ctn_ptr, cpu_id, new_thrd_ptr, initial_regs, uses_fp, edp_ptr, None),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == source,
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> if p == prc_ptr || source == p { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) ==> if p == pre.prc_mp.spec_index(prc_ptr).view().pt_ptr { post.pt_mp.spec_index(p).locking_thread() is None }
                else if p == pre.prc_mp.spec_index(source).view().pt_ptr { !(post.pt_mp.spec_index(p).locking_thread() is Write) }
                else { post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread() },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let post_u = kernel_k_to_kernel_u(*post);
            let mode = LockStateU::Unlocked;
            let lock = post_u.prc_mp[source].pt->Some_0.lock_state;
            let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
            let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
            let unlocked = old_u.prc_mp.insert(source, ProcessU {
                lock_state: mode, pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }),
                ..old_u.prc_mp[source]
            }).insert(prc_ptr, ProcessU {
                lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
                it: None, ..old_u.prc_mp[prc_ptr]
            });
            let process = unlocked.spec_index(prc_ptr);
            post_u.prc_mp == unlocked.insert(prc_ptr, ProcessU { owned_thrds: process.owned_thrds.push(new_thrd_ptr), ..process })
        }),
{
    reveal(kernel_new_thread_fields); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let old_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let mode = LockStateU::Unlocked;
    let lock = post_u.prc_mp[source].pt->Some_0.lock_state;
    let source_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pt_ptr).lower.pt_window_locks;
    let child_windows = whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(prc_ptr).view().pt_ptr).lower.pt_window_locks;
    let unlocked = old_u.prc_mp.insert(source, ProcessU {
        lock_state: mode, pt: Some(PageTableU { lock_state: lock, pt_window_locks: source_windows, ..old_u.prc_mp[source].pt->Some_0 }),
        ..old_u.prc_mp[source]
    }).insert(prc_ptr, ProcessU {
        lock_state: mode, pt: Some(PageTableU { lock_state: mode, pt_window_locks: child_windows, ..old_u.prc_mp[prc_ptr].pt->Some_0 }),
        it: None, ..old_u.prc_mp[prc_ptr]
    });
    let process = unlocked.spec_index(prc_ptr);
    assert_maps_equal!(post_u.prc_mp, unlocked.insert(prc_ptr, ProcessU { owned_thrds: process.owned_thrds.push(new_thrd_ptr), ..process }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, prc_ptr); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, prc_ptr);
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source); reveal(kernel_pagetable_nonlock_fields_unchanged);
    });
}

} // verus!
