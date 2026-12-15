use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

verus! {
/// Write-locking and marking the unmarked container `ctn_ptr` changes only its lock mode and kill mark in the
/// projection.
pub proof fn kernel_container_locked_and_marked_implies_u_step(before: &KernelK, after: &KernelK, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId)
    requires
        *after == (KernelK { ctn_mp: after.ctn_mp, ..*before }),
        before.ctn_mp.dom().contains(ctn_ptr),
        !before.ctn_mp.spec_index(ctn_ptr).locked(),
        after.ctn_mp.unchanged_except(&before.ctn_mp, ctn_ptr),
        after.ctn_mp.spec_index(ctn_ptr).view() == before.ctn_mp.spec_index(ctn_ptr).view(),
        after.ctn_mp.spec_index(ctn_ptr).view_rodata() == before.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        after.ctn_mp.spec_index(ctn_ptr).view_ghost() == before.ctn_mp.spec_index(ctn_ptr).view_ghost(),
        after.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        after.ctn_mp.spec_index(ctn_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*before).ctn_mp.dom().contains(ctn_ptr),
        ({
            let pre = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after) == (KernelU {
                ctn_mp: pre.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.ctn_mp[ctn_ptr] }), ..pre
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(before, after);
    let pre = kernel_k_to_kernel_u(*before);
    let post = kernel_k_to_kernel_u(*after);
    assert_maps_equal!(post.ctn_mp, pre.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, being_killed: true, ..pre.ctn_mp[ctn_ptr] }), c => {
        if before.ctn_mp.dom().contains(c) { kernel_container_projection_at(before, c); kernel_container_projection_at(after, c); }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(before, after); kernel_process_maps_unchanged_implies_u_process_map(before, after);
    kernel_thread_map_unchanged_implies_u_thread_map(before, after); kernel_endpoint_map_unchanged_implies_u_endpoint_map(before, after);
}
}
