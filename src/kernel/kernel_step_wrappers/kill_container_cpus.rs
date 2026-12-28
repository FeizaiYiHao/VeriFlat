use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;

verus! {
/// Write-locking and marking the cpu set of the container `ctn_ptr` changes only that container's cpu-set lock
/// mode and mark in the projection.
pub proof fn kernel_cpu_set_locked_and_marked_implies_u_step(before: &KernelK, after: &KernelK, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId)
    requires
        container_cpu_set_wf(before.ctn_mp, before.cpu_set_mp),
        *after == (KernelK { cpu_set_mp: after.cpu_set_mp, ..*before }),
        before.ctn_mp.dom().contains(ctn_ptr),
        after.cpu_set_mp.unchanged_except(&before.cpu_set_mp, before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
        after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).wlocked_by_thread(cpu_id),
        after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).ctn_mp.dom().contains(ctn_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, cpu_set_killed: true, ..pre.ctn_mp[ctn_ptr] }), ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    container_cpu_set_wf_container_at(before.ctn_mp, before.cpu_set_mp, ctn_ptr);
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(ctn_ptr, ContainerU { cpu_set_lock: LockStateU::WriteLocked { writer: cpu_id }, cpu_set_killed: true, ..pre.ctn_mp[ctn_ptr] }), c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); container_cpu_set_wf_container_at(before.ctn_mp, before.cpu_set_mp, c);
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}

/// Moving the cpu `cpu_id` from the container `source` to `target`, with every cpu-set lock mode and mark kept and the
/// offline request of `source` for that cpu cleared, changes only that cpu's owner and that request, so the
/// projection changes.
pub proof fn kernel_cpu_moved_to_container_implies_u_step(before: &KernelK, after: &KernelK, cpu_id: CpuId, source: RwLockContainerPtr, target: RwLockContainerPtr)
    requires
        container_cpu_set_wf(before.ctn_mp, before.cpu_set_mp),
        container_cpu_offline_flags_wf(before.ctn_mp, before.cpu_offline_mp),
        *after == (KernelK { cpu_arr: after.cpu_arr, cpu_set_mp: after.cpu_set_mp, cpu_offline_mp: after.cpu_offline_mp, cpu_op: after.cpu_op, ..*before }),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        index_valid(NUM_CPUS, cpu_id),
        before.ctn_mp.dom().contains(source),
        source != target,
        forall|i: CpuId| #![trigger after.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id ==> after.cpu_arr.spec_index(i) == before.cpu_arr.spec_index(i),
        before.cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == source,
        after.cpu_arr.spec_index(cpu_id).view().view().view()
            == (CpuView { owning_ctn: target, ctn_depth: after.cpu_arr.spec_index(cpu_id).view().view().view().ctn_depth, ..before.cpu_arr.spec_index(cpu_id).view().view().view() }),
        after.cpu_arr.spec_index(cpu_id).view().lock_state_u() == before.cpu_arr.spec_index(cpu_id).view().lock_state_u(),
        after.cpu_arr.spec_index(cpu_id).view().being_killed() == before.cpu_arr.spec_index(cpu_id).view().being_killed(),
        after.cpu_set_mp.dom() == before.cpu_set_mp.dom(),
        forall|s: RwLockCpuSetPtr| #![trigger after.cpu_set_mp.spec_index(s)] before.cpu_set_mp.dom().contains(s)
            ==> after.cpu_set_mp.spec_index(s).lock_state_u() == before.cpu_set_mp.spec_index(s).lock_state_u() && after.cpu_set_mp.spec_index(s).being_killed() == before.cpu_set_mp.spec_index(s).being_killed(),
        after.cpu_offline_mp.unchanged_except(&before.cpu_offline_mp, cpu_offline_flags_ptr(source)),
        cpu_offline_requests_of(after.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(source)))
            == cpu_offline_requests_of(before.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(source))).update(cpu_id as int, false),
    ensures
        ({
            let pre = kernel_k_to_kernel_u(*before);
            let container = pre.ctn_mp[source];
            &&& pre.ctn_mp.dom().contains(source)
            &&& container.cpu_offline_requests.len() == NUM_CPUS
            &&& kernel_k_to_kernel_u(*after) == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { owning_ctn: target, ..pre.cpu_arr[cpu_id as int] }),
                ctn_mp: pre.ctn_mp.insert(source, ContainerU { cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false), ..container }),
                ..pre
            })
        }),
        kernel_k_to_kernel_u(*before) != kernel_k_to_kernel_u(*after),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    kernel_container_projection_at(before, source);
    container_cpu_offline_flags_wf_container_at(before.ctn_mp, before.cpu_offline_mp, source);
    let container = pre.ctn_mp[source];
    assert(container.cpu_offline_requests.len() == NUM_CPUS) by { reveal(cpu_offline_requests_of); };
    assert_seqs_equal!(post.cpu_arr == pre.cpu_arr.update(cpu_id as int, CpuU { owning_ctn: target, ..pre.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(source, ContainerU { cpu_offline_requests: container.cpu_offline_requests.update(cpu_id as int, false), ..container }), c => {
        if before.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); container_cpu_set_wf_container_at(before.ctn_mp, before.cpu_set_mp, c);
            container_cpu_offline_flags_wf_container_at(before.ctn_mp, before.cpu_offline_mp, c);
        }
    });
    kernel_process_maps_unchanged_implies_u_process_map(before, after); kernel_thread_map_unchanged_implies_u_thread_map(before, after);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
    assert(post.cpu_arr[cpu_id as int].owning_ctn != pre.cpu_arr[cpu_id as int].owning_ctn) by { kernel_cpu_projection_at(before, cpu_id); kernel_cpu_projection_at(after, cpu_id); };
}

/// With no cpu below `bound` in the cpu set of the container `ctn_ptr`, no cpu below `bound` of the projection belongs to that
/// container.
pub proof fn kernel_container_without_cpus_below_implies_u_cpus_below_not_owned(krnl: &KernelK, ctn_ptr: RwLockContainerPtr, bound: CpuId)
    requires
        container_cpu_wf(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr),
        bound <= NUM_CPUS,
        forall|i: CpuId| #![trigger krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(i)]
            i < bound ==> !krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(i),
    ensures
        forall|i: int| #![trigger kernel_k_to_kernel_u(*krnl).cpu_arr[i]] 0 <= i < bound ==> kernel_k_to_kernel_u(*krnl).cpu_arr[i].owning_ctn != ctn_ptr,
{
    let u = kernel_k_to_kernel_u(*krnl);
    let other: RwLockContainerPtr = if ctn_ptr == 0usize { 1usize } else { 0usize };
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl);
    assert_seqs_equal!(u.cpu_arr == Seq::new(NUM_CPUS as nat, |i: int| if i < bound && u.cpu_arr[i].owning_ctn == ctn_ptr { CpuU { owning_ctn: other, ..u.cpu_arr[i] } } else { u.cpu_arr[i] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(krnl, i as usize); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, i as usize); }
    });
}

/// With no cpu in the cpu set of the container `ctn_ptr`, no cpu of the projection belongs to that container.
pub proof fn kernel_container_without_cpus_implies_u(krnl: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        container_cpu_wf(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr),
        forall|i: CpuId| #![trigger krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(i)]
            index_valid(NUM_CPUS, i) ==> !krnl.cpu_set_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).view().owned_cpus.view().contains(i),
    ensures
        forall|i: int| #![trigger kernel_k_to_kernel_u(*krnl).cpu_arr[i]] 0 <= i < NUM_CPUS ==> kernel_k_to_kernel_u(*krnl).cpu_arr[i].owning_ctn != ctn_ptr,
{ kernel_container_without_cpus_below_implies_u_cpus_below_not_owned(krnl, ctn_ptr, NUM_CPUS); }
}
