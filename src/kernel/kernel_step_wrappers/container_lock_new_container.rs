use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};
use crate::*;

verus! {
/// Releasing container `ctn_ptr` and changing nothing else projects to that container unlocked with no write owner.
pub proof fn kernel_container_write_released_implies_u_step(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        pre.ctn_mp.dom().contains(ctn_ptr),
        *post == (KernelK { ctn_mp: post.ctn_mp, ..*pre }),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).locking_thread() is None,
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
    ensures
        ({
            let old_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: old_u.ctn_mp.insert(ctn_ptr, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..old_u.ctn_mp[ctn_ptr] }), ..old_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_container_lock_mode_changed_implies_u_container_map(pre, post, Some(ctn_ptr), LockStateU::Unlocked, None);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    assert_seqs_equal!(kernel_k_to_kernel_u(*post).cpu_arr, kernel_k_to_kernel_u(*pre).cpu_arr, i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, kernel_k_to_kernel_u(*pre).thrd_mp, t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
    });
}
} // verus!
