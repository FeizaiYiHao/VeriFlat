// Module group: `new_thread_finish_maps`, `ipc_pages_tables`, `iommu_table_steps`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_sets_equal};
use crate::*;

// ---- new_thread_finish_maps.rs ----
// Per-key and per-map K->U lemmas of the new-thread exit steps.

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

// ---- ipc_pages_tables.rs ----
verus! {
/// Read-locking `source_table` and read-locking `target_table` (write-locking it when `write_target`) on cpu `cpu_id`, holding their 2M
/// windows, and replacing `thread`'s progress adds `cpu_id` as a reader of the source table and as a reader or the writer of the target
/// table in the complete projection.
pub proof fn kernel_pagetable_pair_rlocked_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, write_target: bool, source: RwLockProcessPtr, target: RwLockProcessPtr, source_table: RwLockPageTableRoot,
    target_table: RwLockPageTableRoot, thread: RwLockThreadPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        source != target,
        source_table != target_table,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(source).view().pt_ptr == source_table,
        pre.prc_mp.spec_index(target).view().pt_ptr == target_table,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && p != source_table && p != target_table ==> post.pt_mp.spec_index(p) == pre.pt_mp.spec_index(p),
        post.pt_lower.view() == pre.pt_lower.view().insert(source_table, post.pt_lower.view().spec_index(source_table)).insert(target_table, post.pt_lower.view().spec_index(target_table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_1g(),
        post.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_1g(),
        post.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts(),
        pre.thrd_mp.dom().contains(thread),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
        post.pt_mp.spec_index(source_table).lock_state_u() == pre.pt_mp.spec_index(source_table).lock_state_u().with_reader(cpu_id),
        post.pt_mp.spec_index(target_table).lock_state_u()
            == if write_target { LockStateU::WriteLocked { writer: cpu_id } } else { pre.pt_mp.spec_index(target_table).lock_state_u().with_reader(cpu_id) },
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            &&& a.thrd_mp.dom().contains(thread)
            &&& a.thrd_mp[thread].syscall_progress == pre.thrd_mp.spec_index(thread).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thrd_mp: a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] }),
                prc_mp: a.prc_mp.insert(source, ProcessU {
                    pt: Some(PageTableU { lock_state: a.prc_mp[source].pt->Some_0.lock_state.with_reader(cpu_id),
                        pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).lower.pt_window_locks, ..a.prc_mp[source].pt->Some_0 }), ..a.prc_mp[source]
                }).insert(target, ProcessU {
                    pt: Some(PageTableU { lock_state: if write_target { LockStateU::WriteLocked { writer: cpu_id } } else { a.prc_mp[target].pt->Some_0.lock_state.with_reader(cpu_id) },
                        pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).lower.pt_window_locks, ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
                }),
                ..a
            })
        }),
{
    kernel_pagetable_pair_lock_modes_and_progress_changed_implies_u_step(pre, post, source, target, source_table, target_table, thread);
    process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, target);
    kernel_pagetable_mappings_projection_at(pre, source); kernel_pagetable_mappings_projection_at(pre, target);
}

/// Releasing cpu `cpu_id`'s read holds on `source_table` and `target_table`, which other readers may keep, dropping their 2M windows, and
/// replacing `thread`'s progress removes `cpu_id` from the readers of both tables in the complete projection.
pub proof fn kernel_pagetable_pair_runlocked_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, source: RwLockProcessPtr, target: RwLockProcessPtr, source_table: RwLockPageTableRoot, target_table: RwLockPageTableRoot,
    thread: RwLockThreadPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        source != target,
        source_table != target_table,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(source).view().pt_ptr == source_table,
        pre.prc_mp.spec_index(target).view().pt_ptr == target_table,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && p != source_table && p != target_table ==> post.pt_mp.spec_index(p) == pre.pt_mp.spec_index(p),
        post.pt_lower.view() == pre.pt_lower.view().insert(source_table, post.pt_lower.view().spec_index(source_table)).insert(target_table, post.pt_lower.view().spec_index(target_table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_1g(),
        post.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_1g(),
        post.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts(),
        pre.thrd_mp.dom().contains(thread),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
        post.pt_mp.spec_index(source_table).lock_state_u() == pre.pt_mp.spec_index(source_table).lock_state_u().without_reader(cpu_id),
        post.pt_mp.spec_index(target_table).lock_state_u() == pre.pt_mp.spec_index(target_table).lock_state_u().without_reader(cpu_id),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            &&& a.thrd_mp.dom().contains(thread)
            &&& a.thrd_mp[thread].syscall_progress == pre.thrd_mp.spec_index(thread).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thrd_mp: a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] }),
                prc_mp: a.prc_mp.insert(source, ProcessU {
                    pt: Some(PageTableU { lock_state: a.prc_mp[source].pt->Some_0.lock_state.without_reader(cpu_id),
                        pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).lower.pt_window_locks, ..a.prc_mp[source].pt->Some_0 }), ..a.prc_mp[source]
                }).insert(target, ProcessU {
                    pt: Some(PageTableU { lock_state: a.prc_mp[target].pt->Some_0.lock_state.without_reader(cpu_id),
                        pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).lower.pt_window_locks, ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
                }),
                ..a
            })
        }),
{
    kernel_pagetable_pair_lock_modes_and_progress_changed_implies_u_step(pre, post, source, target, source_table, target_table, thread);
    process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, target);
    kernel_pagetable_mappings_projection_at(pre, source); kernel_pagetable_mappings_projection_at(pre, target);
}

/// Downgrading cpu `cpu_id`'s write lock on `target_table`, the page table of `target`, to its only read hold under the same token, with
/// the table's contents and every other kernel field kept, adds `cpu_id` as the reader of that table in the complete projection.
pub proof fn kernel_pagetable_downgraded_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, target: RwLockProcessPtr, target_table: RwLockPageTableRoot)
    requires
        process_objects_wf(pre.prc_mp),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(target).view().pt_ptr == target_table,
        *post == (KernelK { pt_mp: post.pt_mp, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, target_table),
        post.pt_mp.spec_index(target_table).view() == pre.pt_mp.spec_index(target_table).view(),
        pre.pt_mp.spec_index(target_table).wlocked_by_thread(cpu_id),
        post.pt_mp.spec_index(target_table).locking_thread() == (RwLockState::Read { reader_mp: Map::empty().insert(cpu_id, pre.pt_mp.spec_index(target_table).locking_thread()->Write_lock_id) }),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            &&& a.prc_mp.dom().contains(target)
            &&& a.prc_mp[target].pt is Some
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                prc_mp: a.prc_mp.insert(target, ProcessU {
                    pt: Some(PageTableU { lock_state: a.prc_mp[target].pt->Some_0.lock_state.with_reader(cpu_id), ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
                }),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, target); kernel_pagetable_mappings_projection_at(pre, target);
    assert(post.pt_mp.spec_index(target_table).lock_state_u() == pre.pt_mp.spec_index(target_table).lock_state_u().with_reader(cpu_id)) by {
        assert(post.pt_mp.spec_index(target_table).locking_thread()->Read_reader_mp.dom() =~= Set::empty().insert(cpu_id));
    };
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(target, ProcessU {
        pt: Some(PageTableU { lock_state: a.prc_mp[target].pt->Some_0.lock_state.with_reader(cpu_id), ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p); } reveal(process_pagetable_wf);
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_thread_map_unchanged_implies_u_thread_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Locking or releasing both page tables of a pages rendezvous, holding or dropping their 2M windows, and
/// replacing `thread`'s progress changes only those two page tables' lock states and that thread's progress in the complete
/// projection: window locks rewrite the lower halves of both tables without changing their mappings.
proof fn kernel_pagetable_pair_lock_modes_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, source: RwLockProcessPtr, target: RwLockProcessPtr, source_table: RwLockPageTableRoot, target_table: RwLockPageTableRoot,
    thread: RwLockThreadPtr,
)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        source != target,
        source_table != target_table,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(source).view().pt_ptr == source_table,
        pre.prc_mp.spec_index(target).view().pt_ptr == target_table,
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && p != source_table && p != target_table ==> post.pt_mp.spec_index(p) == pre.pt_mp.spec_index(p),
        post.pt_lower.view() == pre.pt_lower.view().insert(source_table, post.pt_lower.view().spec_index(source_table)).insert(target_table, post.pt_lower.view().spec_index(target_table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_1g(),
        post.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_1g(),
        post.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts(),
        pre.thrd_mp.dom().contains(thread),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            &&& a.thrd_mp.dom().contains(thread)
            &&& a.thrd_mp[thread].syscall_progress == pre.thrd_mp.spec_index(thread).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                thrd_mp: a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] }),
                prc_mp: a.prc_mp.insert(source, ProcessU {
                    pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(source_table).lock_state_u(),
                        pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).lower.pt_window_locks, ..a.prc_mp[source].pt->Some_0 }), ..a.prc_mp[source]
                }).insert(target, ProcessU {
                    pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(target_table).lock_state_u(),
                        pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).lower.pt_window_locks, ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
                }),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    kernel_thread_projection_at(pre, thread);
    assert_maps_equal!(b.thrd_mp, a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] }), t => {
        if t != thread && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); } else {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
        }
    });
    kernel_pagetable_pair_lock_modes_changed_implies_u_process_map(pre, post, source, target, source_table, target_table);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_seqs_equal!(b.cpu_arr == a.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
    assert_maps_equal!(b.ctn_mp, a.ctn_mp, c => {
        if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_projection_at(post, c); }
    });
    assert_maps_equal!(b.edp_mp, a.edp_mp, e => {
        if pre.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(post, e); }
    });
}

/// Changing only the lock modes, window locks, and lower-level state of the page tables `source_table` and `target_table` of
/// `source` and `target`, with their mappings kept, changes only those two page tables' lock states and window locks in the
/// process map projection.
proof fn kernel_pagetable_pair_lock_modes_changed_implies_u_process_map(
    pre: &KernelK, post: &KernelK, source: RwLockProcessPtr, target: RwLockProcessPtr, source_table: RwLockPageTableRoot, target_table: RwLockPageTableRoot,
)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        source != target,
        source_table != target_table,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(source).view().pt_ptr == source_table,
        pre.prc_mp.spec_index(target).view().pt_ptr == target_table,
        post.prc_mp == pre.prc_mp,
        post.it_mp == pre.it_mp,
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && p != source_table && p != target_table ==> post.pt_mp.spec_index(p) == pre.pt_mp.spec_index(p),
        post.pt_lower.view() == pre.pt_lower.view().insert(source_table, post.pt_lower.view().spec_index(source_table)).insert(target_table, post.pt_lower.view().spec_index(target_table)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).mapping_1g(),
        post.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(source_table).view().higher.pci.mapping_counts(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).mapping_1g(),
        post.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(target_table).view().higher.pci.mapping_counts(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).prc_mp == a.prc_mp.insert(source, ProcessU {
                pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(source_table).lock_state_u(),
                    pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).lower.pt_window_locks, ..a.prc_mp[source].pt->Some_0 }), ..a.prc_mp[source]
            }).insert(target, ProcessU {
                pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(target_table).lock_state_u(),
                    pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).lower.pt_window_locks, ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(source, ProcessU {
        pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(source_table).lock_state_u(), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), source_table).lower.pt_window_locks, ..a.prc_mp[source].pt->Some_0 }), ..a.prc_mp[source]
    }).insert(target, ProcessU {
        pt: Some(PageTableU { lock_state: post.pt_mp.spec_index(target_table).lock_state_u(), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), target_table).lower.pt_window_locks, ..a.prc_mp[target].pt->Some_0 }), ..a.prc_mp[target]
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } reveal(process_pagetable_wf);
    });
}
}

// ---- iommu_table_steps.rs ----
verus! {
/// Invalidating the valid IOTLB domain `did`, with the K-only context cache free to change and no other kernel field
/// changed, changes only that domain of the IOTLB projection, to its new K contents, and keeps every other domain; the
/// projection changes exactly when the IOTLB view does.
pub proof fn kernel_iommu_tlb_domain_invalidated_implies_u_step(pre: &KernelK, post: &KernelK, did: VtdDomainId)
    requires
        pre.iommu_tlb.inv(),
        vtd_domain_id_valid(did),
        *post == (KernelK { iommu_tlb: post.iommu_tlb, ..*pre }),
        post.iommu_tlb.view() == pre.iommu_tlb.view().insert(did, post.iommu_tlb.spec_index(did)),
    ensures
        kernel_k_to_kernel_u(*post) == (KernelU {
            iommu_tlb: kernel_k_to_kernel_u(*pre).iommu_tlb.insert(did, post.iommu_tlb.spec_index(did)), ..kernel_k_to_kernel_u(*pre)
        }),
        kernel_k_to_kernel_u(*post).iommu_tlb.dom() == kernel_k_to_kernel_u(*pre).iommu_tlb.dom(),
        forall|d: VtdDomainId| #![trigger kernel_k_to_kernel_u(*post).iommu_tlb[d]] d != did ==> kernel_k_to_kernel_u(*post).iommu_tlb[d] == kernel_k_to_kernel_u(*pre).iommu_tlb[d],
        (kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*post)) == (pre.iommu_tlb.view() == post.iommu_tlb.view()),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    assert(pre.iommu_tlb.view().dom().contains(did)) by { reveal(IommuTLB::inv); };
}

/// Removing one present 4K entry `iova` of an IOMMU table, together with page bookkeeping, 4K-allocator bookkeeping that keeps
/// every container quota, and K-only bookkeeping of the thread `thrd_ptr`, removes that IOVA from the owning process's user
/// IOMMU mapping and changes nothing else in the complete projection.
pub proof fn kernel_iommu_table_4k_mapping_removed_implies_u_step(pre: &KernelK, post: &KernelK, iommu_table: RwLockPageTableRoot, iova: VAddr, thrd_ptr: RwLockThreadPtr)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        pre.it_mp.dom().contains(iommu_table),
        *post == (KernelK { it_mp: post.it_mp, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, allc_4k_mp: post.allc_4k_mp, ..*pre }),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table),
        post.it_mp.spec_index(iommu_table).locking_thread() == pre.it_mp.spec_index(iommu_table).locking_thread(),
        post.it_mp.spec_index(iommu_table).view().prc_ptr == pre.it_mp.spec_index(iommu_table).view().prc_ptr,
        post.it_mp.spec_index(iommu_table).view().did == pre.it_mp.spec_index(iommu_table).view().did,
        pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova),
        pre.it_mp.spec_index(iommu_table).view().mapping_4k()[iova].present,
        post.it_mp.spec_index(iommu_table).view().mapping_4k() == pre.it_mp.spec_index(iommu_table).view().mapping_4k().remove(iova),
        !pre.prc_mp.spec_index(pre.it_mp.spec_index(iommu_table).view().prc_ptr).view().zombie,
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, &KernelK { it_mp: pre.it_mp, ..*post }),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
    ensures
        ({
            let before = kernel_k_to_kernel_u(*pre);
            let process = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
            &&& before.prc_mp.dom().contains(process)
            &&& before.prc_mp[process].it is Some
            &&& before.prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova)
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                prc_mp: before.prc_mp.insert(process, ProcessU {
                    it: Some(PageTableU { mapping_4k: before.prc_mp[process].it->Some_0.mapping_4k.remove(iova), ..before.prc_mp[process].it->Some_0 }),
                    ..before.prc_mp[process]
                }),
                ..before
            })
        }),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(process_iommu_table_wf);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    let process = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
    kernel_process_projection_at(pre, process); kernel_process_projection_at(post, process);
    assert_maps_equal!(after.prc_mp[process].it->Some_0.mapping_4k, before.prc_mp[process].it->Some_0.mapping_4k.remove(iova), a => {});
    assert_maps_equal!(after.prc_mp, before.prc_mp.insert(process, ProcessU {
        it: Some(PageTableU { mapping_4k: before.prc_mp[process].it->Some_0.mapping_4k.remove(iova), ..before.prc_mp[process].it->Some_0 }),
        ..before.prc_mp[process]
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } });
    assert_maps_equal!(after.thrd_mp, before.thrd_mp, t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(after.ctn_mp, before.ctn_mp, c => {
        if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); } reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    });
    assert(after.prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova) != before.prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova));
}

/// Publishing one present 4K entry at an unmapped IOVA of an IOMMU table, together with page bookkeeping, inserts that
/// entry into the owning process's user IOMMU mapping and changes nothing else in the complete projection.
pub proof fn kernel_iommu_table_4k_mapping_added_implies_u_step(pre: &KernelK, post: &KernelK, iommu_table: RwLockPageTableRoot, iova: VAddr, entry: MapEntry)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        pre.it_mp.dom().contains(iommu_table),
        *post == (KernelK { it_mp: post.it_mp, pg_arr: post.pg_arr, ..*pre }),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table),
        post.it_mp.spec_index(iommu_table).locking_thread() == pre.it_mp.spec_index(iommu_table).locking_thread(),
        post.it_mp.spec_index(iommu_table).view().prc_ptr == pre.it_mp.spec_index(iommu_table).view().prc_ptr,
        !pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova),
        entry.present,
        post.it_mp.spec_index(iommu_table).view().mapping_4k() == pre.it_mp.spec_index(iommu_table).view().mapping_4k().insert(iova, entry),
        post.it_mp.spec_index(iommu_table).view().did == pre.it_mp.spec_index(iommu_table).view().did,
        !pre.prc_mp.spec_index(pre.it_mp.spec_index(iommu_table).view().prc_ptr).view().zombie,
    ensures
        ({
            let before = kernel_k_to_kernel_u(*pre);
            let process = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
            &&& before.prc_mp.dom().contains(process)
            &&& before.prc_mp[process].it is Some
            &&& !before.prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova)
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                prc_mp: before.prc_mp.insert(process, ProcessU {
                    it: Some(PageTableU { mapping_4k: before.prc_mp[process].it->Some_0.mapping_4k.insert(iova, entry), ..before.prc_mp[process].it->Some_0 }),
                    ..before.prc_mp[process]
                }),
                ..before
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(process_iommu_table_wf);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    let process = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
    kernel_process_projection_at(pre, process); kernel_process_projection_at(post, process);
    assert_maps_equal!(after.prc_mp[process].it->Some_0.mapping_4k, before.prc_mp[process].it->Some_0.mapping_4k.insert(iova, entry), a => {});
    assert_maps_equal!(after.prc_mp, before.prc_mp.insert(process, ProcessU {
        it: Some(PageTableU { mapping_4k: before.prc_mp[process].it->Some_0.mapping_4k.insert(iova, entry), ..before.prc_mp[process].it->Some_0 }),
        ..before.prc_mp[process]
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } });
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post);
    kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
}
/// Setting the lock modes of the cpu, the live process `prc_ptr`, the thread `thrd_ptr`, the process's page table, and
/// its IOMMU table and replacing the thread's progress changes only those lock states and that progress in the complete
/// projection, apart from the cpu's running state; the page table may rewrite its lower half without changing its mappings.
pub proof fn kernel_cpu_process_thread_pagetable_iommu_table_lock_states_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, pagetable_ptr: RwLockPageTableRoot, iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        process_objects_wf(pre.prc_mp),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, it_mp: post.it_mp, ..*pre }),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.prc_mp.spec_index(prc_ptr).view() == pre.prc_mp.spec_index(prc_ptr).view(),
        post.prc_mp.spec_index(prc_ptr).view_rodata() == pre.prc_mp.spec_index(prc_ptr).view_rodata(),
        post.prc_mp.spec_index(prc_ptr).view_ghost() == pre.prc_mp.spec_index(prc_ptr).view_ghost(),
        post.prc_mp.spec_index(prc_ptr).being_killed() == pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr),
        post.pt_mp.spec_index(pagetable_ptr).view() == pre.pt_mp.spec_index(pagetable_ptr).view(),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, post.pt_lower.view().spec_index(pagetable_ptr)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g(),
        post.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).view() == pre.it_mp.spec_index(iommu_table_ptr).view(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            &&& pre_u.thrd_mp.dom().contains(thrd_ptr)
            &&& pre_u.prc_mp.dom().contains(prc_ptr)
            &&& process.pt is Some
            &&& process.it is Some
        }),
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }),
                prc_mp: pre_u.prc_mp.insert(prc_ptr, ProcessU {
                    lock_state: post.prc_mp.spec_index(prc_ptr).lock_state_u(),
                    pt: Some(PageTableU {
                        lock_state: post.pt_mp.spec_index(pagetable_ptr).lock_state_u(), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.pt_window_locks,
                        ..process.pt->Some_0
                    }),
                    it: Some(PageTableU { lock_state: post.it_mp.spec_index(iommu_table_ptr).lock_state_u(), ..process.it->Some_0 }), ..process
                }),
                thrd_mp: pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
                    lock_state: post.thrd_mp.spec_index(thrd_ptr).lock_state_u(), syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
                    ..pre_u.thrd_mp.spec_index(thrd_ptr)
                }),
                ..pre_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    assert(pre.pt_mp.dom().contains(pagetable_ptr) && pre.it_mp.dom().contains(iommu_table_ptr)) by { process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, prc_ptr); process_iommu_table_wf_process_at(pre.prc_mp, pre.it_mp, prc_ptr); };
    kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(post, thrd_ptr);
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(post, prc_ptr);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
    kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        lock_state: post.prc_mp.spec_index(prc_ptr).lock_state_u(),
        pt: Some(PageTableU {
            lock_state: post.pt_mp.spec_index(pagetable_ptr).lock_state_u(), pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.pt_window_locks,
            ..process.pt->Some_0
        }),
        it: Some(PageTableU { lock_state: post.it_mp.spec_index(iommu_table_ptr).lock_state_u(), ..process.it->Some_0 }), ..process
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(process_pagetable_wf); reveal(process_iommu_table_wf);
    });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state: post.thrd_mp.spec_index(thrd_ptr).lock_state_u(), syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp.spec_index(thrd_ptr)
    }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
        else { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); }
    });
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Setting the lock modes of the cpu, the container `ctn_ptr`, the live process `prc_ptr`, the thread
/// `thrd_ptr`, and the process's IOMMU table and replacing the thread's progress changes only those lock states and that
/// progress in the complete projection, apart from the cpu's running state.
pub proof fn kernel_cpu_container_process_thread_iommu_table_lock_states_and_progress_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, iommu_table_ptr: RwLockPageTableRoot,
)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, it_mp: post.it_mp, ..*pre }),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).view() == pre.ctn_mp.spec_index(ctn_ptr).view(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).view_ghost() == pre.ctn_mp.spec_index(ctn_ptr).view_ghost(),
        post.ctn_mp.spec_index(ctn_ptr).being_killed() == pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        pre.prc_mp.dom().contains(prc_ptr),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view().it_ptr == Some(iommu_table_ptr),
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.prc_mp.spec_index(prc_ptr).view() == pre.prc_mp.spec_index(prc_ptr).view(),
        post.prc_mp.spec_index(prc_ptr).view_rodata() == pre.prc_mp.spec_index(prc_ptr).view_rodata(),
        post.prc_mp.spec_index(prc_ptr).view_ghost() == pre.prc_mp.spec_index(prc_ptr).view_ghost(),
        post.prc_mp.spec_index(prc_ptr).being_killed() == pre.prc_mp.spec_index(prc_ptr).being_killed(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).view() == pre.it_mp.spec_index(iommu_table_ptr).view(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            &&& pre_u.ctn_mp.dom().contains(ctn_ptr)
            &&& pre_u.thrd_mp.dom().contains(thrd_ptr)
            &&& pre_u.prc_mp.dom().contains(prc_ptr)
            &&& pre_u.prc_mp.spec_index(prc_ptr).it is Some
        }),
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }),
                ctn_mp: pre_u.ctn_mp.insert(ctn_ptr, ContainerU {
                    lock_state: post.ctn_mp.spec_index(ctn_ptr).lock_state_u(), write_owner: post.ctn_mp.spec_index(ctn_ptr).write_owner_u(),
                    ..pre_u.ctn_mp.spec_index(ctn_ptr)
                }),
                prc_mp: pre_u.prc_mp.insert(prc_ptr, ProcessU {
                    lock_state: post.prc_mp.spec_index(prc_ptr).lock_state_u(),
                    it: Some(PageTableU { lock_state: post.it_mp.spec_index(iommu_table_ptr).lock_state_u(), ..process.it->Some_0 }), ..process
                }),
                thrd_mp: pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
                    lock_state: post.thrd_mp.spec_index(thrd_ptr).lock_state_u(), syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
                    ..pre_u.thrd_mp.spec_index(thrd_ptr)
                }),
                ..pre_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    assert(pre.it_mp.dom().contains(iommu_table_ptr)) by { reveal(process_iommu_table_wf); };
    kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(post, thrd_ptr);
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(post, prc_ptr);
    kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(post, ctn_ptr);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(ctn_ptr, ContainerU {
        lock_state: post.ctn_mp.spec_index(ctn_ptr).lock_state_u(), write_owner: post.ctn_mp.spec_index(ctn_ptr).write_owner_u(),
        ..pre_u.ctn_mp.spec_index(ctn_ptr)
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_projection_at(post, c); } });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        lock_state: post.prc_mp.spec_index(prc_ptr).lock_state_u(),
        it: Some(PageTableU { lock_state: post.it_mp.spec_index(iommu_table_ptr).lock_state_u(), ..process.it->Some_0 }), ..process
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(process_iommu_table_wf);
    });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state: post.thrd_mp.spec_index(thrd_ptr).lock_state_u(), syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp.spec_index(thrd_ptr)
    }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
        else { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); }
    });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => {
        if pre.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(post, e); }
    });
}

/// Replacing one thread's quota, temporary cache, and progress and rewriting the structure of the IOMMU table
/// `iommu_table_ptr` without changing its lock mode or mappings, with page bookkeeping, changes only that thread's quota
/// and progress in the complete projection.
pub proof fn kernel_thread_quota_4k_progress_and_iommu_table_structure_changed_implies_u_step(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr, iommu_table_ptr: RwLockPageTableRoot)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        *post == (KernelK { it_mp: post.it_mp, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_allc_cache_4k: post.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view()
        }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).locking_thread() == pre.it_mp.spec_index(iommu_table_ptr).locking_thread(),
        post.it_mp.spec_index(iommu_table_ptr).view().mapping_4k() == pre.it_mp.spec_index(iommu_table_ptr).view().mapping_4k(),
        post.it_mp.spec_index(iommu_table_ptr).view().did == pre.it_mp.spec_index(iommu_table_ptr).view().did,
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
            &&& pre_u.thrd_mp.dom().contains(thrd_ptr)
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).quota_4k == thread.quota_4k
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).syscall_progress == thread.syscall_progress.view()
        }),
        kernel_k_to_kernel_u(*post) == (KernelU {
            thrd_mp: kernel_k_to_kernel_u(*pre).thrd_mp.insert(thrd_ptr, ThreadU {
                quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k, syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
                ..kernel_k_to_kernel_u(*pre).thrd_mp.spec_index(thrd_ptr)
            }),
            ..kernel_k_to_kernel_u(*pre)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(post, thrd_ptr);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(process_iommu_table_wf);
    });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k, syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp[thrd_ptr]
    }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
        else { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// When the IOMMU table `iommu_table`, write-held under `lctx` in `post`, maps no 4K IOVA at an index path below `indices` and
/// the projection of `post` drops `iova`, the IOVA at `indices`, from the IOMMU mapping of the table's live owning process and
/// keeps everything else, that process's least IOMMU 4K leaf is removed.
pub proof fn iommu_table_least_4k_leaf_dropped_implies_kernel_u_process_iommu_leaf_removed(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, iommu_table: RwLockPageTableRoot, iova: VAddr, indices: (L4Index, L3Index, L2Index, L1Index),
)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        pre.it_mp.dom().contains(iommu_table),
        pre.it_mp.spec_index(iommu_table).view().inv(),
        !pre.prc_mp.spec_index(pre.it_mp.spec_index(iommu_table).view().prc_ptr).view().zombie,
        typed_lock_maps_aligned(post, lctx),
        typed_lock_map_contains_mode(lctx.iommu_table_lock_map(), iommu_table, TypedLockMode::Write),
        post.it_mp.spec_index(iommu_table).locking_thread() == pre.it_mp.spec_index(iommu_table).locking_thread(),
        pei_valid(indices.0),
        pei_valid(indices.1),
        pei_valid(indices.2),
        pei_valid(indices.3),
        iova == spec_index2va(indices),
        forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
            #![trigger pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))]
            pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && !spec_l4_index_path_le(indices, (l4i, l3i, l2i, l1i))
                ==> !pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(spec_index2va((l4i, l3i, l2i, l1i))),
        ({
            let before = kernel_k_to_kernel_u(*pre);
            let process = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
            &&& before.prc_mp.dom().contains(process)
            &&& before.prc_mp[process].it is Some
            &&& before.prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova)
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                prc_mp: before.prc_mp.insert(process, ProcessU {
                    it: Some(PageTableU { mapping_4k: before.prc_mp[process].it->Some_0.mapping_4k.remove(iova), ..before.prc_mp[process].it->Some_0 }),
                    ..before.prc_mp[process]
                }),
                ..before
            })
        }),
    ensures
        kernel_u_process_iommu_leaf_removed(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), pre.it_mp.spec_index(iommu_table).view().prc_ptr),
{
    let process = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
    process_iommu_table_wf_table_at(pre.prc_mp, pre.it_mp, iommu_table);
    post.it_mp.typed_lock_map_aligned_write_at(lctx.iommu_table_lock_map(), lctx.thread_id(), iommu_table); kernel_process_projection_at(pre, process);
    broadcast use iova_4k_valid_index_roundtrip, spec_l4_index_path_le_implies_spec_index2va_le;
    let mapping = kernel_k_to_kernel_u(*pre).prc_mp[process].it->Some_0.mapping_4k;
    let kept = kernel_k_to_kernel_u(*post).prc_mp[process].it->Some_0.mapping_4k.dom();
    assert_sets_equal!(mapping.dom().difference(kept), set![iova]);
    assert_maps_equal!(mapping.remove(iova), mapping.restrict(kept));
    reveal(kernel_u_process_iommu_leaf_removed);
}
} // verus!
