use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;

verus! {
/// A cpu that write-holds itself and the container it runs in, the container for the depth of the process it runs, projects
/// to `cpu_and_container_held`.
pub proof fn kernel_cpu_and_container_held_implies_u_cpu_and_container_held(krnl: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(cpu_id),
        ({
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
            &&& cpu.owning_ctn == ctn_ptr
            &&& cpu.current_prc is Some
            &&& krnl.prc_mp.dom().contains(cpu.current_prc->Some_0)
            &&& krnl.ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(krnl.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
        }),
    ensures
        cpu_and_container_held(kernel_k_to_kernel_u(*krnl), cpu_id),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(krnl); kernel_cpu_projection_at(krnl, cpu_id); kernel_container_projection_at(krnl, ctn_ptr);
    kernel_process_projection_at(krnl, krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_prc->Some_0);
}

/// Endpoint creation that releases the caller's process and thread while the cpu and the container stay held projects to
/// `kernel_u_new_endpoint_changed` from the snapshot with the process and the thread unlocked, which differs from the result.
pub proof fn kernel_new_endpoint_fields_and_process_thread_unlocks_implies_u_step(
    pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx,
    new_edp_ptr: RwLockEndpointPtr,
)
    requires
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        thread_cpu_wf(post.thrd_mp, post.cpu_arr),
        pre.prc_mp.dom().contains(prc_ptr),
        kernel_new_endpoint_fields(pre, post, ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr, None),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> {
            &&& post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
            &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
        },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
            pre.prc_mp.dom().contains(p)
                ==> if p == prc_ptr { post.prc_mp.spec_index(p).locking_thread() is None } else { post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread() },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            pre.thrd_mp.dom().contains(p)
                ==> if p == thrd_ptr { post.thrd_mp.spec_index(p).locking_thread() is None } else { post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread() },
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)] pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread(),
        post.edp_mp.spec_index(new_edp_ptr).locking_thread() is None,
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            let mode = LockStateU::Unlocked;
            kernel_u_new_endpoint_changed(KernelU {
                prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
                thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
                ..old_u
            }, kernel_k_to_kernel_u(*post), ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr)
        }),
        kernel_k_to_kernel_u(*post).thrd_mp.spec_index(thrd_ptr).edp_descriptors[edp_idx as int] == Some(new_edp_ptr),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    let old_u = kernel_k_to_kernel_u(*pre);
    let mode = LockStateU::Unlocked;
    let pre_u = KernelU {
        prc_mp: old_u.prc_mp.insert(prc_ptr, ProcessU { lock_state: mode, ..old_u.prc_mp[prc_ptr] }),
        thrd_mp: old_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: mode, ..old_u.thrd_mp.spec_index(thrd_ptr) }),
        ..old_u
    };
    let post_u = kernel_k_to_kernel_u(*post);
    reveal(kernel_new_endpoint_fields);
    if post.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(post, thrd_ptr); } if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert(post_u.cpu_arr == pre_u.cpu_arr) by {
        assert_seqs_equal!(post_u.cpu_arr == old_u.cpu_arr, i => {
            if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(post, i as usize); kernel_cpu_projection_at(pre, i as usize); }
            reveal(kernel_cpu_nonlock_fields_unchanged);
        });
    };
    assert(post_u.ctn_mp == pre_u.ctn_mp.insert(ctn_ptr, ContainerU { owned_edps: pre_u.ctn_mp.spec_index(ctn_ptr).owned_edps.insert(new_edp_ptr), ..pre_u.ctn_mp.spec_index(ctn_ptr) })) by {
        assert_maps_equal!(post_u.ctn_mp,
            old_u.ctn_mp.insert(ctn_ptr, ContainerU { owned_edps: old_u.ctn_mp.spec_index(ctn_ptr).owned_edps.insert(new_edp_ptr), ..old_u.ctn_mp.spec_index(ctn_ptr) }), p => {
            if pre.ctn_mp.dom().contains(p) { kernel_container_projection_at(pre, p); } if post.ctn_mp.dom().contains(p) { kernel_container_projection_at(post, p); }
        });
    };
    kernel_new_endpoint_fields_and_unlocks_implies_u_process_map(pre, post, ctn_ptr, prc_ptr, thrd_ptr, edp_idx, new_edp_ptr);
    kernel_new_endpoint_fields_and_unlocks_implies_u_thread_map(pre, post, ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr);
    kernel_new_endpoint_fields_and_unlocks_implies_u_endpoint_map(pre, post, ctn_ptr, thrd_ptr, edp_idx, new_edp_ptr);
    reveal(kernel_u_new_endpoint_changed);
    assert(cpu_tlb_to_u(*pre) == cpu_tlb_to_u(*post)) by { reveal(kernel_cpu_nonlock_fields_unchanged); kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post); };
    assert(!old_u.edp_mp.dom().contains(new_edp_ptr) && post_u.edp_mp.dom().contains(new_edp_ptr));
}
} // verus!
