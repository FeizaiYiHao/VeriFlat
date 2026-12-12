use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::projection::kernel_lock_states_unchanged_implies_u_container_map;

verus! {
/// Dequeuing under held cpu/process/thread locks leaves the container projection unchanged.
#[verifier::spinoff_prover]
proof fn kernel_thread_dequeued_implies_u_container_map(before: &KernelK, entry: &KernelK, after: &KernelK)
    requires
        kernel_container_nonlock_fields_and_quotas_unchanged(before, entry),
        *after == (KernelK { thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, ..*entry }),
        forall|p: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(p)] before.ctn_mp.dom().contains(p) && after.ctn_mp.dom().contains(p) ==> {
            &&& after.ctn_mp.spec_index(p).locking_thread() == before.ctn_mp.spec_index(p).locking_thread()
            &&& after.ctn_mp.spec_index(p).write_owner_u() == before.ctn_mp.spec_index(p).write_owner_u()
        },
    ensures kernel_k_to_kernel_u(*after).container_map == kernel_k_to_kernel_u(*before).container_map,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before);
    assert_maps_equal!(kernel_k_to_kernel_u(*after).container_map, kernel_k_to_kernel_u(*before).container_map, p => {
        if after.ctn_mp.dom().contains(p) { kernel_container_projection_at(after, p); } if before.ctn_mp.dom().contains(p) { kernel_container_projection_at(before, p); }
        reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    });
}

/// A process map with unchanged nonlock fields and lock states projects to the same process map.
proof fn kernel_thread_dequeued_implies_u_process_map(before: &KernelK, entry: &KernelK, after: &KernelK, lctx: &LocalContext)
    requires
        process_pagetable_wf(after.prc_mp, after.pt_mp),
        process_iommu_table_wf(after.prc_mp, after.it_mp),
        typed_lock_maps_aligned(after, lctx),
        kernel_cpu_process_thread_nonlock_fields_unchanged(before, entry),
        *after == (KernelK { thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, ..*entry }),
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) && after.prc_mp.dom().contains(p) ==>
            after.prc_mp.spec_index(p).locking_thread() == before.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p) && after.pt_mp.dom().contains(p) ==>
            after.pt_mp.spec_index(p).locking_thread() == before.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(after.pt_mp, after.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(before.pt_mp, before.pt_lower.view(), p).lower.pagetable_window_locks,
        forall|p: RwLockPageTableRoot| #![trigger after.it_mp.spec_index(p)] before.it_mp.dom().contains(p) && after.it_mp.dom().contains(p) ==>
            after.it_mp.spec_index(p).locking_thread() == before.it_mp.spec_index(p).locking_thread(),
    ensures
        kernel_k_to_kernel_u(*after).process_map == kernel_k_to_kernel_u(*before).process_map,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.process_map, pre.process_map, p => {
        if after.prc_mp.dom().contains(p) { kernel_process_projection_at(after, p); } if before.prc_mp.dom().contains(p) { kernel_process_projection_at(before, p); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged);
        process_pagetable_wf_process_at(after.prc_mp, after.pt_mp, p); process_iommu_table_wf_process_at(after.prc_mp, after.it_mp, p); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    });
}

/// Write-locking the cpu and both threads and dequeuing the channel head into transit with the running thread projects to that user
/// step; the channel ends write-locked exactly when `channel_held`.
#[verifier::spinoff_prover]
pub proof fn kernel_thread_dequeued_and_locks_changed_implies_u_step(
    before: &KernelK, entry: &KernelK, after: &KernelK, lctx: &LocalContext, cpu_id: CpuId,
    current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, channel_edp_ptr: RwLockEndpointPtr, channel_held: bool,
)
    requires
        after.inv(),
        typed_lock_maps_aligned(after, lctx),
        lctx.cpu_id() == cpu_id,
        before.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        forall|i: CpuId| #![trigger after.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> after.cpu_op.view().view()[i as int] == before.cpu_op.view().view()[i as int],
        (after.cpu_op.view().view()[cpu_id as int] is User) == (before.cpu_op.view().view()[cpu_id as int] is User),
        entry.thrd_mp.dom().contains(current_thrd_ptr),
        entry.thrd_mp.dom().contains(peer_thrd_ptr),
        current_thrd_ptr != peer_thrd_ptr,
        kernel_cpu_process_thread_nonlock_fields_unchanged(before, entry),
        kernel_container_nonlock_fields_and_quotas_unchanged(before, entry),
        kernel_endpoint_nonlock_fields_unchanged(before.ep_mp, entry.ep_mp),
        before.irt.view().owners() == entry.irt.view().owners(),
        before.irt.view().iommu_roots() == entry.irt.view().iommu_roots(),
        before.cpu_tlb.view() == entry.cpu_tlb.view(),
        before.iommu_tlb.view() == entry.iommu_tlb.view(),
        *after == (KernelK { thrd_mp: after.thrd_mp, ep_mp: after.ep_mp, ..*entry }),
        after.thrd_mp.dom() == entry.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] entry.thrd_mp.dom().contains(t) && t != current_thrd_ptr && t != peer_thrd_ptr ==>
            after.thrd_mp.spec_index(t) == entry.thrd_mp.spec_index(t),
        after.thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
            syscall_progress: after.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress, ..entry.thrd_mp.spec_index(current_thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(current_thrd_ptr).being_killed() == entry.thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        !(entry.thrd_mp.spec_index(peer_thrd_ptr).view().state is RUNNING),
        after.thrd_mp.spec_index(peer_thrd_ptr).view().non_ipc_fields_unchanged(&entry.thrd_mp.spec_index(peer_thrd_ptr).view()),
        after.thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if entry.thrd_mp.spec_index(peer_thrd_ptr).view().state is SENDING { IpcWait::Send } else { IpcWait::Receive } }),
        after.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_endpoint_ptr is None,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().caller == entry.thrd_mp.spec_index(peer_thrd_ptr).view().caller,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().callee == entry.thrd_mp.spec_index(peer_thrd_ptr).view().callee,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == entry.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().pager_endpoint_index == entry.thrd_mp.spec_index(peer_thrd_ptr).view().pager_endpoint_index,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().error_code == entry.thrd_mp.spec_index(peer_thrd_ptr).view().error_code,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().trap_frame == entry.thrd_mp.spec_index(peer_thrd_ptr).view().trap_frame,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress == entry.thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress,
        after.thrd_mp.spec_index(peer_thrd_ptr).being_killed() == entry.thrd_mp.spec_index(peer_thrd_ptr).being_killed(),
        after.ep_mp.unchanged_except(&entry.ep_mp, channel_edp_ptr),
        after.ep_mp.spec_index(channel_edp_ptr).view() == (Endpoint { queue: after.ep_mp.spec_index(channel_edp_ptr).view().queue, ..entry.ep_mp.spec_index(channel_edp_ptr).view() }),
        after.ep_mp.spec_index(channel_edp_ptr).view().queue.view() == entry.ep_mp.spec_index(channel_edp_ptr).view().queue.view().skip(1),
        after.ep_mp.spec_index(channel_edp_ptr).being_killed() == entry.ep_mp.spec_index(channel_edp_ptr).being_killed(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), peer_thrd_ptr, TypedLockMode::Write),
        forall|p: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(p)] before.ctn_mp.dom().contains(p) && after.ctn_mp.dom().contains(p) ==> {
            &&& after.ctn_mp.spec_index(p).locking_thread() == before.ctn_mp.spec_index(p).locking_thread()
            &&& after.ctn_mp.spec_index(p).write_owner_u() == before.ctn_mp.spec_index(p).write_owner_u()
        },
        forall|p: RwLockProcessPtr| #![trigger after.prc_mp.spec_index(p)] before.prc_mp.dom().contains(p) && after.prc_mp.dom().contains(p) ==>
            after.prc_mp.spec_index(p).locking_thread() == before.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(p)] before.thrd_mp.dom().contains(p) && after.thrd_mp.dom().contains(p) && p != current_thrd_ptr && p != peer_thrd_ptr ==>
            after.thrd_mp.spec_index(p).locking_thread() == before.thrd_mp.spec_index(p).locking_thread(),
        forall|p: RwLockEndpointPtr| #![trigger after.ep_mp.spec_index(p)] before.ep_mp.dom().contains(p) && after.ep_mp.dom().contains(p) && !(channel_held && p == channel_edp_ptr) ==>
            after.ep_mp.spec_index(p).locking_thread() == before.ep_mp.spec_index(p).locking_thread(),
        channel_held ==> typed_lock_map_contains_mode(lctx.endpoint_lock_map(), channel_edp_ptr, TypedLockMode::Write),
        forall|p: RwLockPageTableRoot| #![trigger after.pt_mp.spec_index(p)] before.pt_mp.dom().contains(p) && after.pt_mp.dom().contains(p) ==>
            after.pt_mp.spec_index(p).locking_thread() == before.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(after.pt_mp, after.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(before.pt_mp, before.pt_lower.view(), p).lower.pagetable_window_locks,
        forall|p: RwLockPageTableRoot| #![trigger after.it_mp.spec_index(p)] before.it_mp.dom().contains(p) && after.it_mp.dom().contains(p) ==>
            after.it_mp.spec_index(p).locking_thread() == before.it_mp.spec_index(p).locking_thread(),
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id ==>
            after.cpu_arr.spec_index(i).value.locking_thread() == before.cpu_arr.spec_index(i).value.locking_thread(),
    ensures
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
        kernel_k_to_kernel_u(*before).thread_map.dom().contains(current_thrd_ptr),
        kernel_k_to_kernel_u(*before).thread_map[current_thrd_ptr].syscall_progress == entry.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view(),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let post = kernel_k_to_kernel_u(*after);
            post == (KernelU {
                cpu_array: pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_array[cpu_id as int] }),
                thread_map: pre.thread_map.insert(current_thrd_ptr, ThreadU {
                    lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: after.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view(), ..pre.thread_map[current_thrd_ptr]
                }).insert(peer_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_endpoint_ptr: None,
                    state: ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if pre.thread_map[peer_thrd_ptr].state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..pre.thread_map[peer_thrd_ptr] }),
                endpoint_map: pre.endpoint_map.insert(channel_edp_ptr, EndpointU {
                    lock_state: if channel_held { LockStateU::WriteLocked { writer: cpu_id } } else { pre.endpoint_map[channel_edp_ptr].lock_state }, queue: pre.endpoint_map[channel_edp_ptr].queue.skip(1),
                    ..pre.endpoint_map[channel_edp_ptr]
                }),
                ..pre
            })
        }),
{
    assert(entry.dflt_pt == before.dflt_pt && entry.pci_bars == before.pci_bars) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    if before.thrd_mp.dom().contains(current_thrd_ptr) { kernel_thread_projection_at(before, current_thrd_ptr); }
    if before.thrd_mp.dom().contains(peer_thrd_ptr) { kernel_thread_projection_at(before, peer_thrd_ptr); }
    if before.ep_mp.dom().contains(channel_edp_ptr) { kernel_endpoint_projection_at(before, channel_edp_ptr); }
    if index_valid(NUM_CPUS, cpu_id) { kernel_cpu_projection_at(before, cpu_id); }
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    after.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), current_thrd_ptr);
    after.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), peer_thrd_ptr);
    if channel_held { after.ep_mp.typed_lock_map_aligned_write_at(lctx.endpoint_lock_map(), lctx.thread_id(), channel_edp_ptr); }
    assert(index_valid(NUM_CPUS, cpu_id) && after.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    assert(post.iommu_root_table == pre.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert(pre.thread_map.dom().contains(current_thrd_ptr) && pre.thread_map[current_thrd_ptr].syscall_progress == entry.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view()) by {
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    };
    assert_seqs_equal!(post.cpu_array == pre.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: after.cpu_op.view().view()[cpu_id as int], ..pre.cpu_array[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    });
    kernel_thread_dequeued_and_locks_changed_implies_u_thread_map(before, entry, after, current_thrd_ptr, peer_thrd_ptr, cpu_id);
    kernel_thread_dequeued_and_locks_changed_implies_u_endpoint_map(before, entry, after, channel_edp_ptr, channel_held, cpu_id);
    kernel_thread_dequeued_implies_u_container_map(before, entry, after);
    kernel_thread_dequeued_implies_u_process_map(before, entry, after, lctx);
}

/// Write-locking both threads, recording the running thread's progress, and moving the channel head into transit with
/// the running thread projects to exactly those two thread entries.
proof fn kernel_thread_dequeued_and_locks_changed_implies_u_thread_map(
    before: &KernelK, entry: &KernelK, after: &KernelK, current_thrd_ptr: RwLockThreadPtr, peer_thrd_ptr: RwLockThreadPtr, cpu_id: CpuId,
)
    requires
        after.cpu_regs.view().view() == entry.cpu_regs.view().view(),
        after.cpu_trap_frame.view().view() == entry.cpu_trap_frame.view().view(),
        forall|i: CpuId| #![trigger after.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) ==> (after.cpu_op.view().view()[i as int] is User) == (before.cpu_op.view().view()[i as int] is User),
        thread_cpu_wf(after.thrd_mp, after.cpu_arr),
        entry.thrd_mp.dom().contains(current_thrd_ptr),
        entry.thrd_mp.dom().contains(peer_thrd_ptr),
        current_thrd_ptr != peer_thrd_ptr,
        kernel_cpu_process_thread_nonlock_fields_unchanged(before, entry),
        after.thrd_mp.dom() == entry.thrd_mp.dom(),
        forall|t: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(t)] entry.thrd_mp.dom().contains(t) && t != current_thrd_ptr && t != peer_thrd_ptr ==>
            after.thrd_mp.spec_index(t) == entry.thrd_mp.spec_index(t),
        after.thrd_mp.spec_index(current_thrd_ptr).view() == (Thread {
            syscall_progress: after.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress, ..entry.thrd_mp.spec_index(current_thrd_ptr).view()
        }),
        after.thrd_mp.spec_index(current_thrd_ptr).being_killed() == entry.thrd_mp.spec_index(current_thrd_ptr).being_killed(),
        after.thrd_mp.spec_index(current_thrd_ptr).wlocked_by_thread(cpu_id),
        !(entry.thrd_mp.spec_index(peer_thrd_ptr).view().state is RUNNING),
        after.thrd_mp.spec_index(peer_thrd_ptr).view().non_ipc_fields_unchanged(&entry.thrd_mp.spec_index(peer_thrd_ptr).view()),
        after.thrd_mp.spec_index(peer_thrd_ptr).view().state == (ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if entry.thrd_mp.spec_index(peer_thrd_ptr).view().state is SENDING { IpcWait::Send } else { IpcWait::Receive } }),
        after.thrd_mp.spec_index(peer_thrd_ptr).view().blocking_endpoint_ptr is None,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().caller == entry.thrd_mp.spec_index(peer_thrd_ptr).view().caller,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().callee == entry.thrd_mp.spec_index(peer_thrd_ptr).view().callee,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload == entry.thrd_mp.spec_index(peer_thrd_ptr).view().ipc_payload,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().pager_endpoint_index == entry.thrd_mp.spec_index(peer_thrd_ptr).view().pager_endpoint_index,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().error_code == entry.thrd_mp.spec_index(peer_thrd_ptr).view().error_code,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().trap_frame == entry.thrd_mp.spec_index(peer_thrd_ptr).view().trap_frame,
        after.thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress == entry.thrd_mp.spec_index(peer_thrd_ptr).view().syscall_progress,
        after.thrd_mp.spec_index(peer_thrd_ptr).being_killed() == entry.thrd_mp.spec_index(peer_thrd_ptr).being_killed(),
        after.thrd_mp.spec_index(peer_thrd_ptr).wlocked_by_thread(cpu_id),
        forall|p: RwLockThreadPtr| #![trigger after.thrd_mp.spec_index(p)] before.thrd_mp.dom().contains(p) && after.thrd_mp.dom().contains(p) && p != current_thrd_ptr && p != peer_thrd_ptr ==>
            after.thrd_mp.spec_index(p).locking_thread() == before.thrd_mp.spec_index(p).locking_thread(),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).thread_map == pre.thread_map.insert(current_thrd_ptr, ThreadU {
                lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: after.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view(), ..pre.thread_map[current_thrd_ptr]
            }).insert(peer_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_endpoint_ptr: None,
                state: ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if pre.thread_map[peer_thrd_ptr].state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..pre.thread_map[peer_thrd_ptr] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.thread_map, pre.thread_map.insert(current_thrd_ptr, ThreadU {
        lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: after.thrd_mp.spec_index(current_thrd_ptr).view().syscall_progress.view(), ..pre.thread_map[current_thrd_ptr]
    }).insert(peer_thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, blocking_endpoint_ptr: None,
        state: ThreadState::IPC_TRANSIT { partner: current_thrd_ptr, wait: if pre.thread_map[peer_thrd_ptr].state is SENDING { IpcWait::Send } else { IpcWait::Receive } }, ..pre.thread_map[peer_thrd_ptr] }), p => {
        if before.thrd_mp.dom().contains(p) { kernel_thread_projection_at(before, p); } if after.thrd_mp.dom().contains(p) { kernel_thread_projection_at(after, p); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); thread_cpu_wf_thread_at(after.thrd_mp, after.cpu_arr, p);
    });
}

/// Dequeuing the channel head projects to the channel endpoint with its queue advanced, write-locked exactly when
/// `channel_held`.
proof fn kernel_thread_dequeued_and_locks_changed_implies_u_endpoint_map(
    before: &KernelK, entry: &KernelK, after: &KernelK, channel_edp_ptr: RwLockEndpointPtr, channel_held: bool, cpu_id: CpuId,
)
    requires
        kernel_endpoint_nonlock_fields_unchanged(before.ep_mp, entry.ep_mp),
        after.ep_mp.unchanged_except(&entry.ep_mp, channel_edp_ptr),
        after.ep_mp.spec_index(channel_edp_ptr).view() == (Endpoint { queue: after.ep_mp.spec_index(channel_edp_ptr).view().queue, ..entry.ep_mp.spec_index(channel_edp_ptr).view() }),
        after.ep_mp.spec_index(channel_edp_ptr).view().queue.view() == entry.ep_mp.spec_index(channel_edp_ptr).view().queue.view().skip(1),
        after.ep_mp.spec_index(channel_edp_ptr).being_killed() == entry.ep_mp.spec_index(channel_edp_ptr).being_killed(),
        forall|p: RwLockEndpointPtr| #![trigger after.ep_mp.spec_index(p)] before.ep_mp.dom().contains(p) && after.ep_mp.dom().contains(p) && !(channel_held && p == channel_edp_ptr) ==>
            after.ep_mp.spec_index(p).locking_thread() == before.ep_mp.spec_index(p).locking_thread(),
        channel_held ==> after.ep_mp.spec_index(channel_edp_ptr).wlocked_by_thread(cpu_id),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).endpoint_map == pre.endpoint_map.insert(channel_edp_ptr, EndpointU {
                lock_state: if channel_held { LockStateU::WriteLocked { writer: cpu_id } } else { pre.endpoint_map[channel_edp_ptr].lock_state }, queue: pre.endpoint_map[channel_edp_ptr].queue.skip(1),
                ..pre.endpoint_map[channel_edp_ptr]
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.endpoint_map, pre.endpoint_map.insert(channel_edp_ptr, EndpointU {
        lock_state: if channel_held { LockStateU::WriteLocked { writer: cpu_id } } else { pre.endpoint_map[channel_edp_ptr].lock_state }, queue: pre.endpoint_map[channel_edp_ptr].queue.skip(1),
        ..pre.endpoint_map[channel_edp_ptr]
    }), p => {
        if before.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(before, p); } if after.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(after, p); }
        reveal(kernel_endpoint_nonlock_fields_unchanged);
    });
}

pub proof fn kernel_process_map_unchanged_implies_u_map(pre: &KernelK, post: &KernelK, lctx: &LocalContext)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        post.prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp),
        kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view()),
        kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp),
        forall|p: RwLockProcessPtr| #![trigger pre.prc_mp.spec_index(p)] #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger pre.it_mp.spec_index(p)] #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger pre.pt_mp.spec_index(p)] #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
    ensures
        ({
            let before = kernel_k_to_kernel_u(*pre);
            let after = kernel_k_to_kernel_u(*post);
            after.process_map == before.process_map
        }),
{
    hide(Map::filter_keys);
    reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(after.process_map, before.process_map, p => {
        if post.prc_mp.dom().contains(p) {
            kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p);
            process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
        }
    });
}

pub proof fn kernel_pagetable_pair_lock_modes_changed_implies_u_map(pre: &KernelK, post: &KernelK, lctx: &LocalContext, source: RwLockProcessPtr, target: RwLockProcessPtr)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        post.prc_mp.typed_lock_map_aligned(lctx.process_lock_map(), lctx.thread_id()),
        post.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp),
        kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view()),
        kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp),
        forall|p: RwLockProcessPtr| #![trigger pre.prc_mp.spec_index(p)] #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger pre.it_mp.spec_index(p)] #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger pre.pt_mp.spec_index(p)] #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) && (p != pre.prc_mp.spec_index(source).view().pagetable && p != pre.prc_mp.spec_index(target).view().pagetable)
                ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        source != target,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pre.prc_mp.spec_index(source).view().pagetable, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pre.prc_mp.spec_index(target).view().pagetable, TypedLockMode::Write),
    ensures
        ({
            let before = kernel_k_to_kernel_u(*pre);
            let after = kernel_k_to_kernel_u(*post);
            let processes = before.process_map;
            let locked_processes = processes.insert(source, ProcessU {
                pagetable: Some(PageTableU {
                    lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks,
                    ..processes[source].pagetable->Some_0
                }), ..processes[source]
            }).insert(target, ProcessU {
                pagetable: Some(PageTableU {
                    lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(target).view().pagetable).lower.pagetable_window_locks,
                    ..processes[target].pagetable->Some_0
                }), ..processes[target]
            });
            after.process_map == locked_processes
        }),
{
    hide(Map::filter_keys);
    post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pre.prc_mp.spec_index(source).view().pagetable);
    post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pre.prc_mp.spec_index(target).view().pagetable);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    let processes = before.process_map;
    let locked_processes = processes.insert(source, ProcessU {
        pagetable: Some(PageTableU {
            lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks,
            ..processes[source].pagetable->Some_0
        }), ..processes[source]
    }).insert(target, ProcessU {
        pagetable: Some(PageTableU {
            lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(target).view().pagetable).lower.pagetable_window_locks,
            ..processes[target].pagetable->Some_0
        }), ..processes[target]
    });
    reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, source); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, target);
    assert_maps_equal!(after.process_map, locked_processes, p => {
        if post.prc_mp.dom().contains(p) {
            kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p);
            process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
        }
    });
}

pub proof fn kernel_cpu_and_two_threads_lock_modes_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu: CpuId,
    caller: RwLockThreadPtr, peer: RwLockThreadPtr, endpoint: RwLockEndpointPtr, tables: Option<(RwLockProcessPtr, RwLockProcessPtr)>,
)
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        typed_lock_maps_aligned(post, lctx),
        index_valid(NUM_CPUS, cpu),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu as int] is User) == (pre.cpu_op.view().view()[cpu as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        pre.thrd_mp.dom().contains(caller),
        pre.thrd_mp.dom().contains(peer),
        pre.ep_mp.dom().contains(endpoint),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
        pre.irt.view().owners() == post.irt.view().owners(),
        pre.irt.view().iommu_roots() == post.irt.view().iommu_roots(),
        pre.cpu_tlb.view() == post.cpu_tlb.view(),
        pre.iommu_tlb.view() == post.iommu_tlb.view(),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), peer, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.endpoint_lock_map(), endpoint, TypedLockMode::Write),
        tables matches Some((source, target)) ==> {
            &&& source != target
            &&& pre.prc_mp.dom().contains(source) && pre.prc_mp.dom().contains(target)
            &&& !pre.prc_mp.spec_index(source).view().zombie && !pre.prc_mp.spec_index(target).view().zombie
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pre.prc_mp.spec_index(source).view().pagetable, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pre.prc_mp.spec_index(target).view().pagetable, TypedLockMode::Write)
        },
        forall|i: CpuId| #![trigger pre.cpu_arr.spec_index(i)] #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu ==>
            post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
        forall|p: RwLockContainerPtr| #![trigger pre.ctn_mp.spec_index(p)] #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) && post.ctn_mp.dom().contains(p)
                ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
        forall|p: RwLockProcessPtr| #![trigger pre.prc_mp.spec_index(p)] #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(p)] #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) && post.thrd_mp.dom().contains(p) && p != caller && p != peer ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread(),
        forall|p: RwLockEndpointPtr| #![trigger pre.ep_mp.spec_index(p)] #![trigger post.ep_mp.spec_index(p)]
            pre.ep_mp.dom().contains(p) && post.ep_mp.dom().contains(p) && p != endpoint ==> post.ep_mp.spec_index(p).locking_thread() == pre.ep_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger pre.it_mp.spec_index(p)] #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger pre.pt_mp.spec_index(p)] #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) && (tables is None || p != pre.prc_mp.spec_index(tables->Some_0.0).view().pagetable && p != pre.prc_mp.spec_index(tables->Some_0.1).view().pagetable)
                ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                    && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
    ensures
        kernel_k_to_kernel_u(*pre).thread_map[caller].owning_proc == pre.thrd_mp.spec_index(caller).view().owning_proc,
        kernel_k_to_kernel_u(*pre).thread_map[peer].owning_proc == pre.thrd_mp.spec_index(peer).view().owning_proc,
        kernel_k_to_kernel_u(*pre).thread_map[caller].owning_container == pre.thrd_mp.spec_index(caller).view().owning_container,
        kernel_k_to_kernel_u(*pre).thread_map[peer].owning_container == pre.thrd_mp.spec_index(peer).view().owning_container,
        pre.cpu_arr.spec_index(cpu).value.locking_thread() is None ==> kernel_k_to_kernel_u(*pre).cpu_array[cpu as int].lock_state is Unlocked,
        kernel_k_to_kernel_u(*post).cpu_array[cpu as int].lock_state is WriteLocked,
        ({
            let before = kernel_k_to_kernel_u(*pre);
            let processes = before.process_map;
            let locked_processes = match tables {
                None => processes,
                Some((source, target)) => processes.insert(source, ProcessU {
                    pagetable: Some(PageTableU {
                        lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks,
                        ..processes[source].pagetable->Some_0
                    }), ..processes[source]
                }).insert(target, ProcessU {
                    pagetable: Some(PageTableU {
                        lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(target).view().pagetable).lower.pagetable_window_locks,
                        ..processes[target].pagetable->Some_0
                    }), ..processes[target]
                }),
            };
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_array: before.cpu_array.update(cpu as int, CpuU { lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, op: post.cpu_op.view().view()[cpu as int], ..before.cpu_array[cpu as int] }),
                process_map: locked_processes,
                thread_map: before.thread_map.insert(caller, ThreadU { lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, ..before.thread_map[caller] }).insert(peer,
                    ThreadU { lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, ..before.thread_map[peer] }),
                endpoint_map: before.endpoint_map.insert(endpoint, EndpointU { lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, ..before.endpoint_map[endpoint] }),
                ..before
            })
        }),
{
    assert(post.dflt_pt == pre.dflt_pt && post.pci_bars == pre.pci_bars) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), caller);
    post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), peer);
    post.ep_mp.typed_lock_map_aligned_write_at(lctx.endpoint_lock_map(), lctx.thread_id(), endpoint);
    assert(post.cpu_arr.spec_index(cpu).value.wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    let processes = before.process_map;
    let locked_processes = match tables {
        None => processes,
        Some((source, target)) => processes.insert(source, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(source).view().pagetable).lower.pagetable_window_locks,
                ..processes[source].pagetable->Some_0
            }), ..processes[source]
        }).insert(target, ProcessU {
            pagetable: Some(PageTableU {
                lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, pagetable_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pre.prc_mp.spec_index(target).view().pagetable).lower.pagetable_window_locks,
                ..processes[target].pagetable->Some_0
            }), ..processes[target]
        }),
    };
    if index_valid(NUM_CPUS, cpu) { kernel_cpu_projection_at(pre, cpu); } if index_valid(NUM_CPUS, cpu) { kernel_cpu_projection_at(post, cpu); }
    if pre.thrd_mp.dom().contains(caller) { kernel_thread_projection_at(pre, caller); } if post.thrd_mp.dom().contains(caller) { kernel_thread_projection_at(post, caller); }
    if pre.thrd_mp.dom().contains(peer) { kernel_thread_projection_at(pre, peer); } if post.thrd_mp.dom().contains(peer) { kernel_thread_projection_at(post, peer); }
    if pre.ep_mp.dom().contains(endpoint) { kernel_endpoint_projection_at(pre, endpoint); }
    assert_seqs_equal!(after.cpu_array == before.cpu_array.update(cpu as int, CpuU { lock_state: LockStateU::WriteLocked { writer: lctx.cpu_id() }, op: post.cpu_op.view().view()[cpu as int], ..before.cpu_array[cpu as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    });
    assert(after.process_map == locked_processes) by {
        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged);
        match tables {
            Some((source, target)) => kernel_pagetable_pair_lock_modes_changed_implies_u_map(pre, post, lctx, source, target),
            None => kernel_process_map_unchanged_implies_u_map(pre, post, lctx),
        }
    };
    kernel_lock_states_unchanged_implies_u_container_map(pre, post);
    kernel_two_threads_write_locked_implies_u_thread_map(pre, post, caller, peer, lctx.cpu_id());
    kernel_endpoint_write_locked_implies_u_endpoint_map(pre, post, endpoint, lctx.cpu_id());
    assert(after.iommu_root_table == before.iommu_root_table) by { reveal(IommuRootTable::to_u); };
}

/// Write-locking `caller` and `peer`, all other thread locks and nonlock thread fields unchanged, projects to those two
/// thread-map lock-state updates.
proof fn kernel_two_threads_write_locked_implies_u_thread_map(pre: &KernelK, post: &KernelK, caller: RwLockThreadPtr, peer: RwLockThreadPtr, cpu_id: CpuId)
    requires
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        pre.thrd_mp.dom().contains(caller) && pre.thrd_mp.dom().contains(peer),
        post.thrd_mp.spec_index(caller).wlocked_by_thread(cpu_id) && post.thrd_mp.spec_index(peer).wlocked_by_thread(cpu_id),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) ==> (post.cpu_op.view().view()[i as int] is User) == (pre.cpu_op.view().view()[i as int] is User),
        forall|p: RwLockThreadPtr| #![trigger pre.thrd_mp.spec_index(p)] #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) && post.thrd_mp.dom().contains(p) && p != caller && p != peer ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread(),
    ensures
        ({
            let before = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).thread_map == before.thread_map.insert(caller, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..before.thread_map[caller] })
                .insert(peer, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..before.thread_map[peer] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(after.thread_map, before.thread_map.insert(caller, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..before.thread_map[caller] })
        .insert(peer, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..before.thread_map[peer] }), p => {
            if pre.thrd_mp.dom().contains(p) { kernel_thread_projection_at(pre, p); } if post.thrd_mp.dom().contains(p) { kernel_thread_projection_at(post, p); }
            reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged); thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, p);
        });
}

/// Write-locking `endpoint`, all other endpoint locks and nonlock endpoint fields unchanged, projects to that
/// endpoint-map lock-state update.
proof fn kernel_endpoint_write_locked_implies_u_endpoint_map(pre: &KernelK, post: &KernelK, endpoint: RwLockEndpointPtr, cpu_id: CpuId)
    requires
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
        pre.ep_mp.dom().contains(endpoint),
        post.ep_mp.spec_index(endpoint).wlocked_by_thread(cpu_id),
        forall|p: RwLockEndpointPtr| #![trigger pre.ep_mp.spec_index(p)] #![trigger post.ep_mp.spec_index(p)]
            pre.ep_mp.dom().contains(p) && post.ep_mp.dom().contains(p) && p != endpoint ==> post.ep_mp.spec_index(p).locking_thread() == pre.ep_mp.spec_index(p).locking_thread(),
    ensures
        kernel_k_to_kernel_u(*post).endpoint_map == kernel_k_to_kernel_u(*pre).endpoint_map.insert(endpoint, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..kernel_k_to_kernel_u(*pre).endpoint_map[endpoint] }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(after.endpoint_map, before.endpoint_map.insert(endpoint, EndpointU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..before.endpoint_map[endpoint] }), p => {
        if pre.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.ep_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
        reveal(kernel_endpoint_nonlock_fields_unchanged);
    });
}

pub proof fn kernel_cpu_process_thread_endpoint_lock_modes_changed_implies_u_step(
    pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    edp_ptr: Option<RwLockEndpointPtr>, write_locked: bool, container: Option<RwLockContainerPtr>, pagetable: bool, cpu_set_unlocked: Option<KernelK>,
)
    requires
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        typed_lock_maps_aligned(post, lctx),
        write_locked ==> lctx.cpu_id() == cpu_id,
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK {
            cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ep_mp: post.ep_mp, sched_mp: post.sched_mp, ctn_mp: post.ctn_mp,
            pt_mp: post.pt_mp, pcid_allc_mp: post.pcid_allc_mp, cpu_set_mp: post.cpu_set_mp, ..*pre
        }),
        match container {
            Some(c) => {
                &&& pre.ctn_mp.dom().contains(c)
                &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, c)
                &&& if write_locked { typed_lock_map_contains_mode(lctx.container_lock_map(), c, TypedLockMode::Write) } else { post.ctn_mp.spec_index(c).locking_thread() is None }
            },
            None => post.ctn_mp == pre.ctn_mp,
        },
        if pagetable {
            let table = post.prc_mp.spec_index(prc_ptr).view().pagetable;
            &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
            &&& post.pt_mp.unchanged_except(&pre.pt_mp, table)
            &&& if write_locked { typed_lock_map_contains_mode(lctx.pagetable_lock_map(), table, TypedLockMode::Write) } else { post.pt_mp.spec_index(table).locking_thread() is None }
        } else { post.pt_mp == pre.pt_mp },
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        post.prc_mp.unchanged_except(&pre.prc_mp, prc_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        match edp_ptr { Some(e) => post.ep_mp.unchanged_except(&pre.ep_mp, e), None => post.ep_mp == pre.ep_mp },
        if write_locked { typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write) } else { post.cpu_arr.spec_index(cpu_id).value.locking_thread() is None },
        if write_locked { typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write) } else { post.prc_mp.spec_index(prc_ptr).locking_thread() is None },
        if write_locked { typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write) } else { post.thrd_mp.spec_index(thrd_ptr).locking_thread() is None },
        edp_ptr is Some ==> if write_locked { typed_lock_map_contains_mode(lctx.endpoint_lock_map(), edp_ptr->Some_0, TypedLockMode::Write) } else { post.ep_mp.spec_index(edp_ptr->Some_0).locking_thread() is None },
        match cpu_set_unlocked {
            Some(mid) => {
                let s = post.ctn_mp.spec_index(container->Some_0).view_rodata().view().cpu_set;
                &&& container is Some
                &&& container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)
                &&& *post == (KernelK { cpu_set_mp: post.cpu_set_mp, ..mid })
                &&& post.cpu_set_mp.unchanged_except(&mid.cpu_set_mp, s)
                &&& post.cpu_set_mp.spec_index(s).being_killed() == mid.cpu_set_mp.spec_index(s).being_killed()
                &&& if write_locked { typed_lock_map_contains_mode(lctx.cpu_set_lock_map(), s, TypedLockMode::Write) } else { post.cpu_set_mp.spec_index(s).locking_thread() is None }
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(pre, &mid)
            },
            None => kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        },
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
    ensures
        forall|c: CpuId| #![trigger kernel_k_to_kernel_u(*pre).cpu_array[c as int]] index_valid(NUM_CPUS, c) ==> kernel_k_to_kernel_u(*pre).cpu_array[c as int] == (CpuU {
            lock_state: pre.cpu_arr.spec_index(c).value.lock_state_u(), owning_container: pre.cpu_arr.spec_index(c).value.view().view().owning_container,
            state: pre.cpu_arr.spec_index(c).value.view().view().state, current_process: pre.cpu_arr.spec_index(c).value.view().view().current_process,
            current_thread: pre.cpu_arr.spec_index(c).value.view().view().current_thread, killed: pre.cpu_arr.spec_index(c).value.being_killed(),
            op: pre.cpu_op.view().view()[c as int],
        }),
        pagetable && post.inv() ==> kernel_k_to_kernel_u(*pre).kernel_l4_end == post.pt_mp.spec_index(post.prc_mp.spec_index(prc_ptr).view().pagetable).view().higher.kernel_l4_end,
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = if write_locked { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_array: old_u.cpu_array.update(cpu_id as int, CpuU { lock_state: mode, op: post.cpu_op.view().view()[cpu_id as int], ..old_u.cpu_array[cpu_id as int] }),
                container_map: match container {
                    Some(c) => old_u.container_map.insert(c, ContainerU {
                        lock_state: mode, lock_process_owner: if write_locked { post.ctn_mp.spec_index(c).write_owner_u() } else { None },
                        cpu_set_lock: if cpu_set_unlocked is Some { mode } else { old_u.container_map[c].cpu_set_lock }, ..old_u.container_map[c]
                    }),
                    None => old_u.container_map,
                },
                process_map: old_u.process_map.insert(prc_ptr, ProcessU {
                    lock_state: mode,
                    pagetable: if pagetable { Some(PageTableU { lock_state: mode, ..old_u.process_map[prc_ptr].pagetable->Some_0 }) } else { old_u.process_map[prc_ptr].pagetable },
                    ..old_u.process_map[prc_ptr]
                }),
                thread_map: old_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thread_map.spec_index(thrd_ptr) }),
                endpoint_map: match edp_ptr {
                    Some(e) => old_u.endpoint_map.insert(e, EndpointU { lock_state: mode, ..old_u.endpoint_map.spec_index(e) }),
                    None => old_u.endpoint_map,
                },
                ..old_u
            })
        }),
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let c = post.cpu_arr.spec_index(cpu_id).value.view().view();
            let thread = post.thrd_mp.spec_index(thrd_ptr);
            let t = thread.view();
            &&& old_u.cpu_array[cpu_id as int] == (CpuU {
                lock_state: pre.cpu_arr.spec_index(cpu_id).value.lock_state_u(), owning_container: c.owning_container, state: c.state,
                current_process: c.current_process, current_thread: c.current_thread, killed: post.cpu_arr.spec_index(cpu_id).value.being_killed(),
                op: pre.cpu_op.view().view()[cpu_id as int],
            })
            &&& old_u.cpu_array.len() == NUM_CPUS
            &&& old_u.container_map.dom() == post.ctn_mp.dom()
            &&& old_u.process_map.dom() == post.prc_mp.dom()
            &&& old_u.thread_map.dom() == post.thrd_mp.dom()
            &&& old_u.endpoint_map.dom() == post.ep_mp.dom()
            &&& old_u.process_map.spec_index(prc_ptr).lock_state == pre.prc_mp.spec_index(prc_ptr).lock_state_u()
            &&& old_u.process_map.spec_index(prc_ptr).killed == post.prc_mp.spec_index(prc_ptr).being_killed()
            &&& old_u.thread_map.spec_index(thrd_ptr) == (ThreadU {
                lock_state: pre.thrd_mp.spec_index(thrd_ptr).lock_state_u(), state: t.state, caller: t.caller, callee: t.callee,
                owning_container: t.owning_container, owning_proc: t.owning_proc, last_cpu: t.last_cpu, quota_4k: t.quota_4k, quota_2m: t.quota_2m, quota_1g: t.quota_1g,
                endpoint_descriptors: t.endpoint_descriptors.view(), blocking_endpoint_ptr: t.blocking_endpoint_ptr, ipc_payload: t.ipc_payload, pager_endpoint_index: t.pager_endpoint_index,
                error_code: t.error_code,
                regs: match t.state {
                    ThreadState::RUNNING { cpu_id } => if pre.cpu_op.view().view()[cpu_id as int] is User { pre.cpu_regs.view().view()[cpu_id as int] } else { pre.cpu_trap_frame.view().view()[cpu_id].value() },
                    _ => t.trap_frame.view()->Some_0,
                },
                syscall_progress: t.syscall_progress.view(), killed: thread.being_killed(),
            })
            &&& edp_ptr is Some ==> old_u.endpoint_map.spec_index(edp_ptr->Some_0).lock_state == pre.ep_mp.spec_index(edp_ptr->Some_0).lock_state_u()
            &&& container matches Some(c) ==> {
                &&& old_u.container_map[c].lock_state == pre.ctn_mp.spec_index(c).lock_state_u()
                &&& cpu_set_unlocked is Some ==> old_u.container_map[c].cpu_set_lock == pre.cpu_set_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().cpu_set).lock_state_u()
                &&& old_u.container_map[c].killed == post.ctn_mp.spec_index(c).being_killed()
                &&& old_u.container_map[c].zombie == post.ctn_mp.spec_index(c).view().zombie
                &&& old_u.container_map[c].depth == post.ctn_mp.spec_index(c).view_rodata().view().depth
                &&& old_u.container_map[c].free_pcids == PcidAllocator::free_pcids(post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allocator).view().ref_counters.view())
            }
            &&& pagetable ==> {
                let table = post.prc_mp.spec_index(prc_ptr).view().pagetable;
                &&& old_u.process_map.spec_index(prc_ptr).pagetable is Some
                &&& old_u.process_map.spec_index(prc_ptr).pagetable->Some_0.lock_state == pre.pt_mp.spec_index(table).lock_state_u()
                &&& old_u.process_map.spec_index(prc_ptr).pagetable->Some_0.mapping_4k == whole_pagetable(post.pt_mp, post.pt_lower.view(), table).to_u(LockStateU::Unlocked).mapping_4k
            }
        }),
{
    kernel_k_to_kernel_u_implies_cpu_array_from_cpu_arr(pre);
    if pagetable && post.inv() { reveal(KernelK::default_pagetable_wf); }
    if write_locked {
        if let Some(c) = container { post.ctn_mp.typed_lock_map_aligned_write_at(lctx.container_lock_map(), lctx.thread_id(), c); }
        if cpu_set_unlocked is Some {
            post.cpu_set_mp.typed_lock_map_aligned_write_at(lctx.cpu_set_lock_map(), lctx.thread_id(), post.ctn_mp.spec_index(container->Some_0).view_rodata().view().cpu_set);
        }
        if pagetable { post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), post.prc_mp.spec_index(prc_ptr).view().pagetable); }
        post.prc_mp.typed_lock_map_aligned_write_at(lctx.process_lock_map(), lctx.thread_id(), prc_ptr);
        post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
        if edp_ptr is Some { post.ep_mp.typed_lock_map_aligned_write_at(lctx.endpoint_lock_map(), lctx.thread_id(), edp_ptr->Some_0); }
        assert(post.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    }
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged);
    reveal(kernel_process_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
    reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    let mode = if write_locked { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
    kernel_cpu_lock_mode_changed_implies_u_cpu_array(pre, post, cpu_id, mode);
    kernel_container_lock_mode_changed_implies_u_container_map(pre, post, container, mode, cpu_set_unlocked);
    kernel_process_lock_mode_changed_implies_u_process_map(pre, post, prc_ptr, mode, pagetable);
    kernel_thread_lock_mode_changed_implies_u_thread_map(pre, post, thrd_ptr, mode);
    kernel_endpoint_lock_mode_changed_implies_u_endpoint_map(pre, post, edp_ptr, mode);
    kernel_cpu_projection_at(pre, cpu_id);
    if pre.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(pre, prc_ptr); } if post.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(post, prc_ptr); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    if let Some(c) = container { if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); } }
    if pre.ep_mp.dom().contains(edp_ptr->Some_0) { kernel_endpoint_projection_at(pre, edp_ptr->Some_0); }
}

#[verifier::spinoff_prover]
pub(super) proof fn kernel_ipc_block_fields_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    waiting_state: ThreadState, payload: IpcPayload, flushed_default_pcid: bool, )
    requires
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_ipc_block_fields(pre, post, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_ipc_block_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post),
            cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_ipc_block_changed); reveal(kernel_ipc_block_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id); if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_user_projection_at(pre, thrd_ptr); }
    if pre.ep_mp.dom().contains(edp_ptr) { kernel_endpoint_user_projection_at(pre, edp_ptr); }
    if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc); }
    kernel_cpu_state_set_and_current_cleared_implies_u_cpu_array(pre, post, cpu_id, CpuState::Idle);
    kernel_container_nonlock_fields_and_locks_unchanged_implies_u_container_map(pre, post);
    kernel_process_nonlock_fields_and_locks_unchanged_implies_u_process_map(pre, post);
    kernel_ipc_block_fields_implies_u_thread_map(pre, post, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid);
    kernel_ipc_block_fields_implies_u_endpoint_map(pre, post, cpu_id, thrd_ptr, edp_ptr, edp_idx, waiting_state, payload, flushed_default_pcid);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { pre.irt.view().to_u_eq_owners_and_attached(); post.irt.view().to_u_eq_owners_and_attached(); };
}

pub(super) proof fn kernel_ipc_call_handoff_fields_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    callee_ptr: RwLockThreadPtr, in_interrupt: bool, flushed_pcid: Option<Pcid>, )
    requires
        post.inv(),
        kernel_ipc_call_handoff_fields(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_ipc_call_handoff_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post),
            cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_ipc_call_handoff_changed); reveal(kernel_ipc_call_handoff_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id);
    if pre.thrd_mp.dom().contains(caller_ptr) { kernel_thread_user_projection_at(pre, caller_ptr); } if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); }
    if pre.ep_mp.dom().contains(edp_ptr) { kernel_endpoint_user_projection_at(pre, edp_ptr); }
    if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(caller_ptr).view().owning_proc); }
    if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(callee_ptr).view().owning_proc); }
    kernel_ipc_call_handoff_fields_implies_u_cpu_array(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid);
    kernel_container_nonlock_fields_and_locks_unchanged_implies_u_container_map(pre, post);
    kernel_process_nonlock_fields_and_locks_unchanged_implies_u_process_map(pre, post);
    kernel_ipc_call_handoff_fields_implies_u_thread_map(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid);
    kernel_ipc_call_handoff_fields_implies_u_endpoint_map(pre, post, cpu_id, caller_ptr, edp_ptr, edp_idx, callee_ptr, in_interrupt, flushed_pcid);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { pre.irt.view().to_u_eq_owners_and_attached(); post.irt.view().to_u_eq_owners_and_attached(); };
    if let Some(pcid) = flushed_pcid { cpu_tlb_subset_of_cacheable_implies_cpu_tlb_subset_of_cacheable_u(post, cpu_id, pcid, post.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.structure_cache((cpu_id, pcid))); }
}

pub(super) proof fn kernel_ipc_accept_call_fields_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_ptr: RwLockThreadPtr, )
    requires
        kernel_ipc_accept_call_fields(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr),
    ensures
        kernel_u_ipc_accept_call_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post),
            cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_ipc_accept_call_changed);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    reveal(kernel_ipc_accept_call_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id); if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); }
    if pre.thrd_mp.dom().contains(caller_ptr) { kernel_thread_user_projection_at(pre, caller_ptr); }
    if pre.ep_mp.dom().contains(edp_ptr) { kernel_endpoint_user_projection_at(pre, edp_ptr); }
    if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(callee_ptr).view().owning_proc); }
    let callee = pre_u.thread_map.spec_index(callee_ptr);
    let caller = pre_u.thread_map.spec_index(caller_ptr);
    let endpoint = pre_u.endpoint_map.spec_index(edp_ptr);
    assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    assert(post_u.container_map == pre_u.container_map && post_u.process_map == pre_u.process_map) by {
        reveal(kernel_k_to_kernel_u); kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_process_maps_unchanged_implies_u_process_map(pre, post);
    };
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(callee_ptr, ThreadU { caller: Some(caller_ptr), ..callee }).insert(caller_ptr, ThreadU {
        state: ThreadState::WAITING_REPLY { in_interrupt: caller.state->CALLING_in_interrupt }, callee: Some(callee_ptr), blocking_endpoint_ptr: None, ..caller
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.endpoint_map, pre_u.endpoint_map.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }), e => {
        if pre.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); }
        if post.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); }
    });
}

pub(super) proof fn kernel_ipc_reply_handoff_fields_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>, )
    requires
        post.inv(),
        kernel_ipc_reply_handoff_fields(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_ipc_reply_handoff_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post),
            cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_ipc_reply_handoff_changed); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    kernel_ipc_reply_handoff_fields_implies_u_cpu_array(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid);
    kernel_ipc_reply_handoff_fields_implies_u_thread_map(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid);
    kernel_ipc_reply_handoff_fields_implies_u_process_map(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid);
    kernel_ipc_reply_handoff_fields_implies_u_container_map(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid);
    reveal(kernel_ipc_reply_handoff_fields);
    kernel_cpu_user_projection_at(pre, cpu_id); if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); }
    if pre.thrd_mp.dom().contains(caller_ptr) { kernel_thread_user_projection_at(pre, caller_ptr); }
    if pre.ep_mp.dom().contains(edp_ptr) { kernel_endpoint_user_projection_at(pre, edp_ptr); }
    if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(callee_ptr).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(callee_ptr).view().owning_proc); }
    if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_ptr).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(caller_ptr).view().owning_proc); }
    let endpoint = pre_u.endpoint_map.spec_index(edp_ptr);
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { pre.irt.view().to_u_eq_owners_and_attached(); post.irt.view().to_u_eq_owners_and_attached(); };
    assert_maps_equal!(post_u.endpoint_map, pre_u.endpoint_map.insert(edp_ptr, EndpointU {
        queue: endpoint.queue.push(callee_ptr), queue_state: if endpoint.queue.len() == 0 { EndpointState::RECEIVE } else { endpoint.queue_state }, ..endpoint
    }), e => { if pre.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
    if let Some(pcid) = flushed_pcid { cpu_tlb_subset_of_cacheable_implies_cpu_tlb_subset_of_cacheable_u(post, cpu_id, pcid, post.cpu_tlb.spec_index((cpu_id, pcid)), post.cpu_tlb.structure_cache((cpu_id, pcid))); }
}

/// The reply-handoff fields project to the cpu array with only `cpu_id` switched to the caller.
proof fn kernel_ipc_reply_handoff_fields_implies_u_cpu_array(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>, )
    requires kernel_ipc_reply_handoff_fields(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let cpu = pre_u.cpu_array[cpu_id as int];
            post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU { current_process: Some(pre_u.thread_map.spec_index(caller_ptr).owning_proc), current_thread: Some(caller_ptr), ..cpu })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_reply_handoff_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(caller_ptr) { kernel_thread_user_projection_at(pre, caller_ptr); } if index_valid(NUM_CPUS, cpu_id) { kernel_cpu_user_projection_at(pre, cpu_id); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_array[cpu_id as int];
    assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array.update(cpu_id as int, CpuU {
        current_process: Some(pre_u.thread_map.spec_index(caller_ptr).owning_proc), current_thread: Some(caller_ptr), ..cpu
    }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
}

/// The reply-handoff fields project to the thread map with the callee waiting on the endpoint and the caller running.
proof fn kernel_ipc_reply_handoff_fields_implies_u_thread_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>, )
    requires
        kernel_ipc_reply_handoff_fields(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let callee = pre_u.thread_map.spec_index(callee_ptr);
            let caller = pre_u.thread_map.spec_index(caller_ptr);
            post_u.thread_map == pre_u.thread_map.insert(callee_ptr, ThreadU {
                state: ThreadState::RECEIVING_CALL, caller: None, blocking_endpoint_ptr: Some(edp_ptr), ipc_payload: IpcPayload::Empty, ..callee
            }).insert(caller_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, callee: None, last_cpu: cpu_id, ..caller })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_reply_handoff_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(callee_ptr) { kernel_thread_user_projection_at(pre, callee_ptr); } if pre.thrd_mp.dom().contains(caller_ptr) { kernel_thread_user_projection_at(pre, caller_ptr); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let callee = pre_u.thread_map.spec_index(callee_ptr);
    let caller = pre_u.thread_map.spec_index(caller_ptr);
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(callee_ptr, ThreadU {
        state: ThreadState::RECEIVING_CALL, caller: None, blocking_endpoint_ptr: Some(edp_ptr), ipc_payload: IpcPayload::Empty, ..callee
    }).insert(caller_ptr, ThreadU { state: ThreadState::RUNNING { cpu_id }, callee: None, last_cpu: cpu_id, ..caller }), t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); }
        if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); }
        thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
        let c = post.thrd_mp.spec_index(t).view().state->RUNNING_cpu_id;
        if c != cpu_id { vstd::map::axiom_map_remove_different(pre.cpu_trap_frame.view().view(), c, cpu_id); vstd::map::axiom_map_remove_different(post.cpu_trap_frame.view().view(), c, cpu_id); }
    });
}

/// The reply-handoff fields leave the process map projection unchanged.
proof fn kernel_ipc_reply_handoff_fields_implies_u_process_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>, )
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_ipc_reply_handoff_fields(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
    ensures kernel_k_to_kernel_u_unfolded(*post).process_map == kernel_k_to_kernel_u_unfolded(*pre).process_map,
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_reply_handoff_fields); reveal(kernel_process_nonlock_fields_unchanged); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.process_map, pre_u.process_map, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p); reveal(kernel_pagetable_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
    });
}

/// The reply-handoff fields leave the container map projection unchanged.
proof fn kernel_ipc_reply_handoff_fields_implies_u_container_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, callee_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr, edp_idx: EndpointIdx,
    caller_ptr: RwLockThreadPtr, flushed_pcid: Option<Pcid>, )
    requires
        kernel_ipc_reply_handoff_fields(pre, post, cpu_id, callee_ptr, edp_ptr, edp_idx, caller_ptr, flushed_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures kernel_k_to_kernel_u_unfolded(*post).container_map == kernel_k_to_kernel_u_unfolded(*pre).container_map,
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_reply_handoff_fields); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_maps_equal!(post_u.container_map, pre_u.container_map, c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

pub(super) proof fn kernel_ipc_rendezvous_fields_implies_u_step(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, )
    requires
        post.inv(),
        kernel_ipc_rendezvous_fields(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        post.cpu_regs.view().view() == pre.cpu_regs.view().view(),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) && post.ctn_mp.dom().contains(p)
                ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) && post.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread(),
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            pre.ep_mp.dom().contains(p) && post.ep_mp.dom().contains(p) ==> post.ep_mp.spec_index(p).locking_thread() == pre.ep_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
        post.cpu_set_mp.dom() == pre.cpu_set_mp.dom(),
        forall|p: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(p)]
            pre.cpu_set_mp.dom().contains(p) ==> post.cpu_set_mp.spec_index(p).locking_thread() == pre.cpu_set_mp.spec_index(p).locking_thread() && post.cpu_set_mp.spec_index(p).being_killed() == pre.cpu_set_mp.spec_index(p).being_killed(),
    ensures
        kernel_u_ipc_rendezvous_changed(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post),
            cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_ipc_rendezvous_changed); reveal(kernel_ipc_rendezvous_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_user_projection_at(pre, cpu_id); if pre.thrd_mp.dom().contains(caller_thrd_ptr) { kernel_thread_user_projection_at(pre, caller_thrd_ptr); }
    if pre.thrd_mp.dom().contains(peer_thrd_ptr) { kernel_thread_user_projection_at(pre, peer_thrd_ptr); }
    if pre.ep_mp.dom().contains(edp_ptr) { kernel_endpoint_user_projection_at(pre, edp_ptr); }
    if pre.prc_mp.dom().contains(pre.thrd_mp.spec_index(caller_thrd_ptr).view().owning_proc) { kernel_process_user_projection_at(pre, pre.thrd_mp.spec_index(caller_thrd_ptr).view().owning_proc); }
    if pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_container) { kernel_container_user_projection_at(pre, pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_container); }
    if let Some((transfer, receiver)) = cpu_transfer { kernel_cpu_user_projection_at(pre, transfer); if pre.thrd_mp.dom().contains(receiver) { kernel_thread_user_projection_at(pre, receiver); } }
    if let Some((bdf, sender, receiver)) = pci_transfer {
        let old_did = match pre.prc_mp.spec_index(sender).view().iommu_table { Some(t) => pre.it_mp.spec_index(t).view().did, None => None };
        if pre.prc_mp.dom().contains(sender) {
            kernel_process_user_projection_at(pre, sender); kernel_process_user_projection_at(post, sender); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, sender);
        }
        if pre.prc_mp.dom().contains(receiver) { kernel_process_user_projection_at(pre, receiver); }
        pre.irt.view().to_u_eq_owners_and_attached();
        if iommu_roots2attached(pre.irt.view().iommu_roots())[bdf.0 as int][bdf.1 as int][bdf.2 as int] && old_did is Some {
            assert(post.iommu_tlb.view().dom().contains(old_did->Some_0));
            assert(vtd_domain_id_valid(old_did->Some_0)) by { reveal(IommuTLB::inv); };
            iommu_tlb_subset_of_cacheable_implies_iommu_tlb_subset_of_cacheable_u(post, old_did->Some_0, post.iommu_tlb.spec_index(old_did->Some_0));
        }
    }
    kernel_ipc_rendezvous_fields_implies_u_cpu_array(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer);
    kernel_ipc_rendezvous_fields_implies_u_container_map(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer);
    kernel_ipc_rendezvous_fields_implies_u_process_map(pre, post, pci_transfer);
    kernel_ipc_rendezvous_fields_implies_u_iommu_root_table(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer);
    kernel_ipc_rendezvous_fields_implies_u_thread_map(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer);
    kernel_ipc_rendezvous_fields_implies_u_endpoint_map(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer);
}

/// The rendezvous fields project to the cpu array with only a handed-over cpu moved to the receiver's container.
#[verifier::spinoff_prover]
proof fn kernel_ipc_rendezvous_fields_implies_u_cpu_array(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, )
    requires
        kernel_ipc_rendezvous_fields(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            post_u.cpu_array == match cpu_transfer {
                Some((transfer_cpu, receiver)) => pre_u.cpu_array.update(transfer_cpu as int, CpuU {
                    owning_container: pre_u.thread_map.spec_index(receiver).owning_container, ..pre_u.cpu_array[transfer_cpu as int]
                }),
                None => pre_u.cpu_array,
            }
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_rendezvous_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    match cpu_transfer {
        Some((transfer_cpu, receiver)) => {
            if pre.thrd_mp.dom().contains(receiver) { kernel_thread_user_projection_at(pre, receiver); } if index_valid(NUM_CPUS, transfer_cpu) { kernel_cpu_user_projection_at(pre, transfer_cpu); }
            assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array.update(transfer_cpu as int, CpuU {
                owning_container: pre_u.thread_map.spec_index(receiver).owning_container, ..pre_u.cpu_array[transfer_cpu as int]
            }), i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
        },
        None => { assert_seqs_equal!(post_u.cpu_array == pre_u.cpu_array, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } }); },
    }
}

/// The rendezvous fields project to the container map with only the peer pushed onto its wake cpu's scheduler queue.
proof fn kernel_ipc_rendezvous_fields_implies_u_container_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, )
    requires
        container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp),
        kernel_ipc_rendezvous_fields(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) && post.ctn_mp.dom().contains(p)
                ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread() && post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
        post.cpu_set_mp.dom() == pre.cpu_set_mp.dom(),
        forall|p: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(p)]
            pre.cpu_set_mp.dom().contains(p) ==> post.cpu_set_mp.spec_index(p).locking_thread() == pre.cpu_set_mp.spec_index(p).locking_thread() && post.cpu_set_mp.spec_index(p).being_killed() == pre.cpu_set_mp.spec_index(p).being_killed(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let peer = pre_u.thread_map.spec_index(peer_thrd_ptr);
            let caller = pre_u.thread_map.spec_index(caller_thrd_ptr);
            let wake_cpu = if peer.owning_container == caller.owning_container { cpu_id } else { peer.last_cpu };
            let container = pre_u.container_map.spec_index(peer.owning_container);
            post_u.container_map == pre_u.container_map.insert(peer.owning_container, ContainerU {
                scheduler: container.scheduler.update(wake_cpu as int, container.scheduler[wake_cpu as int].push(peer_thrd_ptr)), ..container
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_rendezvous_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(peer_thrd_ptr) { kernel_thread_user_projection_at(pre, peer_thrd_ptr); } if pre.thrd_mp.dom().contains(caller_thrd_ptr) { kernel_thread_user_projection_at(pre, caller_thrd_ptr); }
    if pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_container) { kernel_container_user_projection_at(pre, pre.thrd_mp.spec_index(peer_thrd_ptr).view().owning_container); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let peer = pre_u.thread_map.spec_index(peer_thrd_ptr);
    let container = pre_u.container_map.spec_index(peer.owning_container);
    let caller = pre_u.thread_map.spec_index(caller_thrd_ptr);
    let wake_cpu = if peer.owning_container == caller.owning_container { cpu_id } else { peer.last_cpu };
    assert_maps_equal!(post_u.container_map, pre_u.container_map.insert(peer.owning_container, ContainerU {
        scheduler: container.scheduler.update(wake_cpu as int, container.scheduler[wake_cpu as int].push(peer_thrd_ptr)), ..container
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } reveal(container_cpu_set_wf); });
}

/// The rendezvous fields project to the process map with only a handed-over PCI function moved from the sender's to the
/// receiver's page-table PCI function array.
proof fn kernel_ipc_rendezvous_fields_implies_u_process_map(
    pre: &KernelK, post: &KernelK, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, )
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        pci_transfer is None ==> kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view()),
        pci_transfer is None ==> kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp),
        pci_transfer is None ==> kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp),
        pci_transfer matches Some((bdf, sender, receiver)) ==> {
            &&& pre.prc_mp.dom().contains(sender)
            &&& pre.prc_mp.dom().contains(receiver)
            &&& sender != receiver
            &&& !pre.prc_mp.spec_index(sender).view().zombie
            &&& !pre.prc_mp.spec_index(receiver).view().zombie
            &&& post.pt_mp.dom() == pre.pt_mp.dom()
            &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
                pre.pt_mp.dom().contains(p) ==> {
                    let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
                    let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
                    let counts = before.higher.pci.mapping_counts();
                    &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
                    &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
                    &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
                    &&& after.higher.pci.mapping_counts() == if p == pre.prc_mp.spec_index(sender).view().pagetable { counts.remove(bdf) }
                        else if p == pre.prc_mp.spec_index(receiver).view().pagetable { counts.insert(bdf, 0) } else { counts }
                }
            &&& post.it_mp.dom() == pre.it_mp.dom()
            &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
                pre.it_mp.dom().contains(p) ==> {
                    let before = pre.it_mp.spec_index(p).view();
                    let after = post.it_mp.spec_index(p).view();
                    &&& pre.prc_mp.spec_index(sender).view().iommu_table != Some(p) ==> after.did == before.did
                    &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
                }
            &&& post.prc_mp.dom() == pre.prc_mp.dom()
            &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
                pre.prc_mp.dom().contains(p) ==> {
                    let a = pre.prc_mp.spec_index(p);
                    let b = post.prc_mp.spec_index(p);
                    &&& b.view().zombie == a.view().zombie
                    &&& b.view().pagetable == a.view().pagetable
                    &&& b.view().iommu_table == a.view().iommu_table
                    &&& b.view().quota_4k == a.view().quota_4k
                    &&& b.view().quota_2m == a.view().quota_2m
                    &&& b.view().quota_1g == a.view().quota_1g
                    &&& b.view().children.view() == a.view().children.view()
                    &&& b.view_rodata().view().parent == a.view_rodata().view().parent
                    &&& b.view_rodata().view().depth == a.view_rodata().view().depth
                    &&& b.view_rodata().view().pcid == a.view_rodata().view().pcid
                    &&& b.view_rodata().view().owning_container == a.view_rodata().view().owning_container
                    &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
                    &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
                    &&& b.being_killed() == a.being_killed()
                    &&& b.view().owned_threads.view() == a.view().owned_threads.view()
                }
        },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            &&& post_u.process_map == match pci_transfer {
                Some((bdf, sender, receiver)) => {
                    let s = pre_u.process_map.spec_index(sender);
                    let r = pre_u.process_map.spec_index(receiver);
                    let s_pt = s.pagetable->Some_0;
                    let r_pt = r.pagetable->Some_0;
                    let s_table = match s.iommu_table { Some(t) => Some(PageTableU { did: post_u.process_map.spec_index(sender).iommu_table->Some_0.did, ..t }), None => None };
                    pre_u.process_map.insert(sender, ProcessU { iommu_table: s_table, pagetable: Some(PageTableU { pci_functions: s_pt.pci_functions.remove(bdf), ..s_pt }), ..s })
                        .insert(receiver, ProcessU { pagetable: Some(PageTableU { pci_functions: r_pt.pci_functions.insert(bdf, 0), ..r_pt }), ..r })
                },
                None => pre_u.process_map,
            }
        }),
{
    match pci_transfer {
        Some((bdf, sender, receiver)) => { kernel_ipc_rendezvous_fields_implies_u_process_map_pci_moved(pre, post, bdf, sender, receiver); },
        None => { kernel_process_nonlock_fields_and_locks_unchanged_implies_u_process_map(pre, post); },
    }
}

/// Process fields equal except the PCI function `bdf` moved from `sender`'s to `receiver`'s page-table PCI function array
/// project to that process-map update.
proof fn kernel_ipc_rendezvous_fields_implies_u_process_map_pci_moved(
    pre: &KernelK, post: &KernelK, bdf: PciBdf, sender: RwLockProcessPtr, receiver: RwLockProcessPtr, )
    requires
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        pre.prc_mp.dom().contains(sender),
        pre.prc_mp.dom().contains(receiver),
        sender != receiver,
        !pre.prc_mp.spec_index(sender).view().zombie,
        !pre.prc_mp.spec_index(receiver).view().zombie,
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
            pre.pt_mp.dom().contains(p) ==> {
                let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
                let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
                let counts = before.higher.pci.mapping_counts();
                &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
                &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
                &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
                &&& after.higher.pci.mapping_counts() == if p == pre.prc_mp.spec_index(sender).view().pagetable { counts.remove(bdf) }
                    else if p == pre.prc_mp.spec_index(receiver).view().pagetable { counts.insert(bdf, 0) } else { counts }
            },
        post.it_mp.dom() == pre.it_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) ==> {
                let before = pre.it_mp.spec_index(p).view();
                let after = post.it_mp.spec_index(p).view();
                &&& pre.prc_mp.spec_index(sender).view().iommu_table != Some(p) ==> after.did == before.did
                &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            },
        post.prc_mp.dom() == pre.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) ==> {
                let a = pre.prc_mp.spec_index(p);
                let b = post.prc_mp.spec_index(p);
                &&& b.view().zombie == a.view().zombie
                &&& b.view().pagetable == a.view().pagetable
                &&& b.view().iommu_table == a.view().iommu_table
                &&& b.view().quota_4k == a.view().quota_4k
                &&& b.view().quota_2m == a.view().quota_2m
                &&& b.view().quota_1g == a.view().quota_1g
                &&& b.view().children.view() == a.view().children.view()
                &&& b.view_rodata().view().parent == a.view_rodata().view().parent
                &&& b.view_rodata().view().depth == a.view_rodata().view().depth
                &&& b.view_rodata().view().pcid == a.view_rodata().view().pcid
                &&& b.view_rodata().view().owning_container == a.view_rodata().view().owning_container
                &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
                &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
                &&& b.being_killed() == a.being_killed()
                &&& b.view().owned_threads.view() == a.view().owned_threads.view()
            },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p) && post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && post.pt_mp.dom().contains(p) ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
                && whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
            pre.it_mp.dom().contains(p) && post.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let s = pre_u.process_map.spec_index(sender);
            let r = pre_u.process_map.spec_index(receiver);
            let s_pt = s.pagetable->Some_0;
            let r_pt = r.pagetable->Some_0;
            let s_table = match s.iommu_table { Some(t) => Some(PageTableU { did: post_u.process_map.spec_index(sender).iommu_table->Some_0.did, ..t }), None => None };
            &&& post_u.process_map == pre_u.process_map.insert(sender, ProcessU { iommu_table: s_table, pagetable: Some(PageTableU { pci_functions: s_pt.pci_functions.remove(bdf), ..s_pt }), ..s })
                .insert(receiver, ProcessU { pagetable: Some(PageTableU { pci_functions: r_pt.pci_functions.insert(bdf, 0), ..r_pt }), ..r })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let s = pre_u.process_map.spec_index(sender);
    let r = pre_u.process_map.spec_index(receiver);
    let s_pt = s.pagetable->Some_0;
    let r_pt = r.pagetable->Some_0;
    let s_table = match s.iommu_table { Some(t) => Some(PageTableU { did: post_u.process_map.spec_index(sender).iommu_table->Some_0.did, ..t }), None => None };
    process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, sender);
    process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, sender); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, receiver);
    assert_maps_equal!(post_u.process_map, pre_u.process_map.insert(sender, ProcessU { iommu_table: s_table, pagetable: Some(PageTableU { pci_functions: s_pt.pci_functions.remove(bdf), ..s_pt }), ..s })
        .insert(receiver, ProcessU { pagetable: Some(PageTableU { pci_functions: r_pt.pci_functions.insert(bdf, 0), ..r_pt }), ..r }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
    });
}

/// The rendezvous fields project to the root table with only a handed-over PCI function owned, detached, by the receiver.
proof fn kernel_ipc_rendezvous_fields_implies_u_iommu_root_table(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, )
    requires
        kernel_ipc_rendezvous_fields(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            post_u.iommu_root_table == match pci_transfer {
                Some((bdf, _, receiver)) => IommuRootTableU {
                    owners: per_bdf_update(pre_u.iommu_root_table.owners, bdf.0 as int, bdf.1 as int, bdf.2 as int, Some(receiver)),
                    attached: per_bdf_update(pre_u.iommu_root_table.attached, bdf.0 as int, bdf.1 as int, bdf.2 as int, false),
                },
                None => pre_u.iommu_root_table,
            }
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_rendezvous_fields); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    pre.irt.view().to_u_eq_owners_and_attached(); post.irt.view().to_u_eq_owners_and_attached();
    if let Some((bdf, _, receiver)) = pci_transfer {
        let attached = per_bdf_update(pre_u.iommu_root_table.attached, bdf.0 as int, bdf.1 as int, bdf.2 as int, false);
        assert_seqs_equal!(post_u.iommu_root_table.attached == attached, b => {
            assert_seqs_equal!(post_u.iommu_root_table.attached[b] == attached[b], d => {
                assert_seqs_equal!(post_u.iommu_root_table.attached[b][d] == attached[b][d], f => {
                    assert((post.irt.view().spec_index_iommu_root(b as usize, d as usize, f as usize) is Some) == attached[b][d][f]);
                });
            });
        });
    }
}

/// The rendezvous fields project to the thread map with only the peer scheduled on its wake cpu with `peer_result`.
proof fn kernel_ipc_rendezvous_fields_implies_u_thread_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, )
    requires
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_ipc_rendezvous_fields(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p) && post.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let peer = pre_u.thread_map.spec_index(peer_thrd_ptr);
            let caller = pre_u.thread_map.spec_index(caller_thrd_ptr);
            let wake_cpu = if peer.owning_container == caller.owning_container { cpu_id } else { peer.last_cpu };
            post_u.thread_map == pre_u.thread_map.insert(peer_thrd_ptr, ThreadU {
                state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, error_code: Some(peer_result), ..peer
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_rendezvous_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.thrd_mp.dom().contains(caller_thrd_ptr) { kernel_thread_user_projection_at(pre, caller_thrd_ptr); } if pre.thrd_mp.dom().contains(peer_thrd_ptr) { kernel_thread_user_projection_at(pre, peer_thrd_ptr); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let peer = pre_u.thread_map.spec_index(peer_thrd_ptr);
    let caller = pre_u.thread_map.spec_index(caller_thrd_ptr);
    let wake_cpu = if peer.owning_container == caller.owning_container { cpu_id } else { peer.last_cpu };
    assert_maps_equal!(post_u.thread_map, pre_u.thread_map.insert(peer_thrd_ptr, ThreadU {
        state: ThreadState::SCHEDULED { cpu_id: wake_cpu }, blocking_endpoint_ptr: None, ipc_payload: IpcPayload::Empty, error_code: Some(peer_result), ..peer
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
}

/// The rendezvous fields project to the endpoint map with only the peer dequeued from the endpoint.
#[verifier::spinoff_prover]
proof fn kernel_ipc_rendezvous_fields_implies_u_endpoint_map(
    pre: &KernelK, post: &KernelK, cpu_id: CpuId, caller_thrd_ptr: RwLockThreadPtr, edp_ptr: RwLockEndpointPtr,
    edp_idx: EndpointIdx, waiting_state: ThreadState, peer_thrd_ptr: RwLockThreadPtr, peer_result: RetValueType,
    cpu_transfer: Option<(CpuId, RwLockThreadPtr)>, pci_transfer: Option<(PciBdf, RwLockProcessPtr, RwLockProcessPtr)>, )
    requires
        kernel_ipc_rendezvous_fields(pre, post, cpu_id, caller_thrd_ptr, edp_ptr, edp_idx, waiting_state, peer_thrd_ptr, peer_result, cpu_transfer, pci_transfer),
        forall|p: RwLockEndpointPtr| #![trigger post.ep_mp.spec_index(p)]
            pre.ep_mp.dom().contains(p) && post.ep_mp.dom().contains(p) ==> post.ep_mp.spec_index(p).locking_thread() == pre.ep_mp.spec_index(p).locking_thread(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let post_u = kernel_k_to_kernel_u_unfolded(*post);
            let endpoint = pre_u.endpoint_map.spec_index(edp_ptr);
            post_u.endpoint_map == pre_u.endpoint_map.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_ipc_rendezvous_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    if pre.ep_mp.dom().contains(edp_ptr) { kernel_endpoint_user_projection_at(pre, edp_ptr); }
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let endpoint = pre_u.endpoint_map.spec_index(edp_ptr);
    assert_maps_equal!(post_u.endpoint_map, pre_u.endpoint_map.insert(edp_ptr, EndpointU { queue: endpoint.queue.skip(1), ..endpoint }), e => {
        if pre.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); }
        if post.ep_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); }
    });
}

} // verus!
