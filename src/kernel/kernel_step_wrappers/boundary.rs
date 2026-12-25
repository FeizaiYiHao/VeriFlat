use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_sets_equal};
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::kernel_step_spec::kernel_u_new_thread_changed;

verus! {
pub(super) proof fn kernel_thread_quota_4k_changed_implies_u_neq(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr, delta: int)
    requires
        delta != 0,
        kernel_thread_quota_4k_changed(pre, post, thrd_ptr, delta),
    ensures kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    assert(kernel_k_to_kernel_u(*pre).thrd_mp.spec_index(thrd_ptr).quota_4k != kernel_k_to_kernel_u(*post).thrd_mp.spec_index(thrd_ptr).quota_4k) by {
        reveal(kernel_thread_quota_4k_changed); kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(post, thrd_ptr);
    };
}

pub(super) proof fn kernel_container2process_quota_4k_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_container2process_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_container2process_quota_4k_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, ctn_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_container2process_quota_4k_moved); reveal(kernel_container2process_quota_4k_moved); reveal(kernel_endpoint_nonlock_fields_unchanged);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_container_user_projection_at(pre, ctn_ptr); kernel_process_user_projection_at(pre, prc_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
    kernel_container2process_quota_4k_moved_implies_u_container_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
    kernel_container2process_quota_4k_moved_implies_u_process_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
}

/// Moving `delta` 4K quota from a container to its running process lowers only that container's quota in the
/// container projection.
proof fn kernel_container2process_quota_4k_moved_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        kernel_container2process_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let container = pre_u.ctn_mp.spec_index(ctn_ptr);
            kernel_k_to_kernel_u_unfolded(*post).ctn_mp == pre_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_4k: (container.quota_4k as int - delta) as usize, ..container })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_container2process_quota_4k_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let container = pre_u.ctn_mp.spec_index(ctn_ptr);
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(ctn_ptr, ContainerU {
        quota_4k: (container.quota_4k as int - delta) as usize, ..container
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

/// Moving `delta` 4K quota from a container to its running process raises only that process's quota in the
/// process projection.
proof fn kernel_container2process_quota_4k_moved_implies_u_process_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_container2process_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u_unfolded(*post).prc_mp == pre_u.prc_mp.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int + delta) as usize, ..process })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_container2process_quota_4k_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_4k: (process.quota_4k as int + delta) as usize, ..process
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
    });
}

pub(super) proof fn kernel_process2container_quota_4k_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_process2container_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_process2container_quota_4k_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, ctn_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_process2container_quota_4k_moved); reveal(kernel_process2container_quota_4k_moved); reveal(kernel_endpoint_nonlock_fields_unchanged);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_container_user_projection_at(pre, ctn_ptr); kernel_process_user_projection_at(pre, prc_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
    kernel_process2container_quota_4k_moved_implies_u_container_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
    kernel_process2container_quota_4k_moved_implies_u_process_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
}

/// Returning `delta` 4K quota from a running process to its container raises only that container's quota in the
/// container projection.
proof fn kernel_process2container_quota_4k_moved_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        kernel_process2container_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let container = pre_u.ctn_mp.spec_index(ctn_ptr);
            kernel_k_to_kernel_u_unfolded(*post).ctn_mp == pre_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_4k: (container.quota_4k as int + delta) as usize, ..container })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_process2container_quota_4k_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let container = pre_u.ctn_mp.spec_index(ctn_ptr);
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(ctn_ptr, ContainerU {
        quota_4k: (container.quota_4k as int + delta) as usize, ..container
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

/// Returning `delta` 4K quota from a running process to its container lowers only that process's quota in the
/// process projection.
proof fn kernel_process2container_quota_4k_moved_implies_u_process_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_process2container_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u_unfolded(*post).prc_mp == pre_u.prc_mp.insert(prc_ptr, ProcessU { quota_4k: (process.quota_4k as int - delta) as usize, ..process })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_process2container_quota_4k_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_4k: (process.quota_4k as int - delta) as usize, ..process
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
    });
}

pub(super) proof fn kernel_process2thread_quota_4k_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int)
    requires kernel_process2thread_quota_4k_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
    ensures
        kernel_u_process2thread_quota_4k_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, thrd_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_process2thread_quota_4k_moved); reveal(kernel_process2thread_quota_4k_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_process_user_projection_at(pre, prc_ptr); kernel_thread_user_projection_at(pre, thrd_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    let thread = pre_u.thrd_mp.spec_index(thrd_ptr);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        quota_4k: (thread.quota_4k as int + delta) as usize, ..thread
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_4k: (process.quota_4k as int - delta) as usize, ..process
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); } });
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp, c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
}

pub(super) proof fn kernel_thread2process_quota_4k_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int)
    requires kernel_thread2process_quota_4k_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
    ensures
        kernel_u_thread2process_quota_4k_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, thrd_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_thread2process_quota_4k_moved); reveal(kernel_thread2process_quota_4k_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_process_user_projection_at(pre, prc_ptr); kernel_thread_user_projection_at(pre, thrd_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    let thread = pre_u.thrd_mp.spec_index(thrd_ptr);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        quota_4k: (thread.quota_4k as int - delta) as usize, ..thread
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_4k: (process.quota_4k as int + delta) as usize, ..process
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); } });
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp, c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
}

/// `kernel_u_container2process_quota_moved` at the page size `size` is the per-size relation of that size.
pub proof fn kernel_u_container2process_quota_moved_implies_sized_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize)
    requires kernel_u_container2process_quota_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta, size),
    ensures
        size is SZ4k ==> kernel_u_container2process_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        size is SZ2m ==> kernel_u_container2process_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        size is SZ1g ==> kernel_u_container2process_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
{ reveal(kernel_u_container2process_quota_moved); }

/// `kernel_u_process2thread_quota_moved` at the page size `size` is the per-size relation of that size.
pub proof fn kernel_u_process2thread_quota_moved_implies_sized_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize)
    requires kernel_u_process2thread_quota_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta, size),
    ensures
        size is SZ4k ==> kernel_u_process2thread_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        size is SZ2m ==> kernel_u_process2thread_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        size is SZ1g ==> kernel_u_process2thread_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
{ reveal(kernel_u_process2thread_quota_moved); }

/// `kernel_u_process2container_quota_moved` at the page size `size` is the per-size relation of that size.
pub proof fn kernel_u_process2container_quota_moved_implies_sized_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize)
    requires kernel_u_process2container_quota_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta, size),
    ensures
        size is SZ4k ==> kernel_u_process2container_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        size is SZ2m ==> kernel_u_process2container_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        size is SZ1g ==> kernel_u_process2container_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
{ reveal(kernel_u_process2container_quota_moved); }

/// `kernel_u_thread2process_quota_moved` at the page size `size` is the per-size relation of that size.
pub proof fn kernel_u_thread2process_quota_moved_implies_sized_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize)
    requires kernel_u_thread2process_quota_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta, size),
    ensures
        size is SZ4k ==> kernel_u_thread2process_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        size is SZ2m ==> kernel_u_thread2process_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        size is SZ1g ==> kernel_u_thread2process_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
{ reveal(kernel_u_thread2process_quota_moved); }

pub(super) proof fn kernel_container2process_quota_2m_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_container2process_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_container2process_quota_2m_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, ctn_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_container2process_quota_2m_moved); reveal(kernel_container2process_quota_2m_moved); reveal(kernel_endpoint_nonlock_fields_unchanged);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_container_user_projection_at(pre, ctn_ptr); kernel_process_user_projection_at(pre, prc_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
    kernel_container2process_quota_2m_moved_implies_u_container_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
    kernel_container2process_quota_2m_moved_implies_u_process_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
}

/// Moving `delta` 2M quota from a container to its running process lowers only that container's quota in the
/// container projection.
proof fn kernel_container2process_quota_2m_moved_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        kernel_container2process_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let container = pre_u.ctn_mp.spec_index(ctn_ptr);
            kernel_k_to_kernel_u_unfolded(*post).ctn_mp == pre_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_2m: (container.quota_2m as int - delta) as usize, ..container })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_container2process_quota_2m_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let container = pre_u.ctn_mp.spec_index(ctn_ptr);
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(ctn_ptr, ContainerU {
        quota_2m: (container.quota_2m as int - delta) as usize, ..container
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

/// Moving `delta` 2M quota from a container to its running process raises only that process's quota in the
/// process projection.
proof fn kernel_container2process_quota_2m_moved_implies_u_process_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_container2process_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u_unfolded(*post).prc_mp == pre_u.prc_mp.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int + delta) as usize, ..process })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_container2process_quota_2m_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_2m: (process.quota_2m as int + delta) as usize, ..process
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
    });
}

pub(super) proof fn kernel_process2container_quota_2m_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_process2container_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_process2container_quota_2m_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, ctn_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_process2container_quota_2m_moved); reveal(kernel_process2container_quota_2m_moved); reveal(kernel_endpoint_nonlock_fields_unchanged);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_container_user_projection_at(pre, ctn_ptr); kernel_process_user_projection_at(pre, prc_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp, t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
    kernel_process2container_quota_2m_moved_implies_u_container_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
    kernel_process2container_quota_2m_moved_implies_u_process_map(pre, post, cpu_id, prc_ptr, ctn_ptr, delta);
}

/// Returning `delta` 2M quota from a running process to its container raises only that container's quota in the
/// container projection.
proof fn kernel_process2container_quota_2m_moved_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        kernel_process2container_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let container = pre_u.ctn_mp.spec_index(ctn_ptr);
            kernel_k_to_kernel_u_unfolded(*post).ctn_mp == pre_u.ctn_mp.insert(ctn_ptr, ContainerU { quota_2m: (container.quota_2m as int + delta) as usize, ..container })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_process2container_quota_2m_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let container = pre_u.ctn_mp.spec_index(ctn_ptr);
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp.insert(ctn_ptr, ContainerU {
        quota_2m: (container.quota_2m as int + delta) as usize, ..container
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

/// Returning `delta` 2M quota from a running process to its container lowers only that process's quota in the
/// process projection.
proof fn kernel_process2container_quota_2m_moved_implies_u_process_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        kernel_process2container_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u_unfolded(*post).prc_mp == pre_u.prc_mp.insert(prc_ptr, ProcessU { quota_2m: (process.quota_2m as int - delta) as usize, ..process })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_process2container_quota_2m_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_2m: (process.quota_2m as int - delta) as usize, ..process
    }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p);
    });
}

pub(super) proof fn kernel_process2thread_quota_2m_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int)
    requires kernel_process2thread_quota_2m_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
    ensures
        kernel_u_process2thread_quota_2m_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, thrd_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_process2thread_quota_2m_moved); reveal(kernel_process2thread_quota_2m_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_process_user_projection_at(pre, prc_ptr); kernel_thread_user_projection_at(pre, thrd_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    let thread = pre_u.thrd_mp.spec_index(thrd_ptr);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        quota_2m: (thread.quota_2m as int + delta) as usize, ..thread
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_2m: (process.quota_2m as int - delta) as usize, ..process
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); } });
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp, c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
}

pub(super) proof fn kernel_thread2process_quota_2m_moved_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int)
    requires kernel_thread2process_quota_2m_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
    ensures
        kernel_u_thread2process_quota_2m_moved(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, prc_ptr, thrd_ptr, delta),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_thread2process_quota_2m_moved); reveal(kernel_thread2process_quota_2m_moved);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_process_user_projection_at(pre, prc_ptr); kernel_thread_user_projection_at(pre, thrd_ptr);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    let thread = pre_u.thrd_mp.spec_index(thrd_ptr);
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        quota_2m: (thread.quota_2m as int - delta) as usize, ..thread
    }), t => { if pre.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_user_projection_at(post, t); } });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU {
        quota_2m: (process.quota_2m as int + delta) as usize, ..process
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_user_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_user_projection_at(post, p); } });
    assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp, c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
    assert_maps_equal!(post_u.edp_mp, pre_u.edp_mp, e => { if pre.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(pre, e); } if post.edp_mp.dom().contains(e) { kernel_endpoint_user_projection_at(post, e); } });
}

/// K→U: setting one request bit of the caller container's table changes only that
/// `ContainerU.cpu_offline_requests` entry.
pub(super) proof fn kernel_cpu_offline_request_changed_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId, held: bool)
    requires
        kernel_cpu_offline_request_changed(pre, post, cpu_id, ctn_ptr, target_cpu_id, held),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) && (!held || p != pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn)
                ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        held ==> cpu_and_container_held(kernel_k_to_kernel_u_unfolded(*pre), cpu_id),
        kernel_u_cpu_offline_request_changed(if held { cpu_and_container_unlocked(kernel_k_to_kernel_u_unfolded(*pre), cpu_id) } else { kernel_k_to_kernel_u_unfolded(*pre) },
            kernel_k_to_kernel_u_unfolded(*post), cpu_id, ctn_ptr, target_cpu_id),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_cpu_offline_request_changed); reveal(kernel_cpu_offline_request_changed);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let owner = pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn;
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_cpu_user_projection_at(pre, target_cpu_id);
    kernel_container_user_projection_at(pre, ctn_ptr); kernel_container_user_projection_at(pre, owner);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let base = if held { cpu_and_container_unlocked(pre_u, cpu_id) } else { pre_u };
    let container = pre_u.ctn_mp.spec_index(ctn_ptr);
    assert(container.cpu_offline_requests.len() == NUM_CPUS && !container.cpu_offline_requests[target_cpu_id as int]) by { reveal(cpu_offline_requests_of); };
    if held {
        let prc_ptr = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_prc->Some_0;
        kernel_process_user_projection_at(pre, prc_ptr);
    }
    assert_seqs_equal!(post_u.cpu_arr == base.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); } });
    kernel_cpu_offline_request_changed_implies_u_container_map(pre, post, cpu_id, ctn_ptr, target_cpu_id, held);
    assert(post_u.thrd_mp == pre_u.thrd_mp && post_u.edp_mp == pre_u.edp_mp && post_u.prc_mp == pre_u.prc_mp) by {
        reveal(kernel_k_to_kernel_u); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post); kernel_process_maps_unchanged_implies_u_process_map(pre, post);
        assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, kernel_k_to_kernel_u(*pre).thrd_mp, t => {
            if pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
        });
    };
}

/// K→U: setting one request bit of the target container's table changes only that container's `cpu_offline_requests`
/// in the container projection, after releasing the caller's container on the child path.
proof fn kernel_cpu_offline_request_changed_implies_u_container_map(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId, held: bool)
    requires
        kernel_cpu_offline_request_changed(pre, post, cpu_id, ctn_ptr, target_cpu_id, held),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) && (!held || p != pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn)
                ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
            let owner = pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn;
            let base = if held { pre_u.ctn_mp.insert(owner, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..pre_u.ctn_mp[owner] }) } else { pre_u.ctn_mp };
            let container = pre_u.ctn_mp.spec_index(ctn_ptr);
            kernel_k_to_kernel_u_unfolded(*post).ctn_mp == base.insert(ctn_ptr, ContainerU {
                cpu_offline_requests: container.cpu_offline_requests.update(target_cpu_id as int, true), ..container
            })
        }),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_cpu_offline_request_changed); reveal(container_cpu_set_wf); reveal(container_cpu_offline_flags_wf);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let owner = pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn;
    let base = if held { pre_u.ctn_mp.insert(owner, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, ..pre_u.ctn_mp[owner] }) } else { pre_u.ctn_mp };
    let container = pre_u.ctn_mp.spec_index(ctn_ptr);
    assert_maps_equal!(post_u.ctn_mp, base.insert(ctn_ptr, ContainerU {
        cpu_offline_requests: container.cpu_offline_requests.update(target_cpu_id as int, true), ..container
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
}

/// K→U: publishing Idle on an Off cpu changes only that `CpuU.state`, after releasing the cpu and the caller's container
/// on the child path.
pub(super) proof fn kernel_cpu_online_changed_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId, held: bool)
    requires
        kernel_cpu_online_changed(pre, post, cpu_id, ctn_ptr, target_cpu_id, held),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
            pre.ctn_mp.dom().contains(p) && (!held || p != pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn)
                ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        held ==> cpu_and_container_held(kernel_k_to_kernel_u_unfolded(*pre), cpu_id),
        kernel_u_cpu_online_changed(if held { cpu_and_container_unlocked(kernel_k_to_kernel_u_unfolded(*pre), cpu_id) } else { kernel_k_to_kernel_u_unfolded(*pre) },
            kernel_k_to_kernel_u_unfolded(*post), cpu_id, ctn_ptr, target_cpu_id),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_cpu_online_changed); reveal(kernel_cpu_online_changed); reveal(container_cpu_set_wf);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let owner = pre.cpu_arr.spec_index(cpu_id).value.view().view().owning_ctn;
    kernel_cpu_user_projection_at(pre, cpu_id); kernel_cpu_user_projection_at(pre, target_cpu_id);
    kernel_container_user_projection_at(pre, ctn_ptr); kernel_container_user_projection_at(pre, owner);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    // the two cases apart: each sees its own base state, not a conditional one
    if held {
        let prc_ptr = pre.cpu_arr.spec_index(cpu_id).value.view().view().current_prc->Some_0;
        kernel_process_user_projection_at(pre, prc_ptr);
        let base = cpu_and_container_unlocked(pre_u, cpu_id);
        let target_cpu = base.cpu_arr[target_cpu_id as int];
        assert_seqs_equal!(post_u.cpu_arr == base.cpu_arr.update(target_cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, ..target_cpu }), i => {
            if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); }
        });
        assert_maps_equal!(post_u.ctn_mp, base.ctn_mp,
            c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
    } else {
        let target_cpu = pre_u.cpu_arr[target_cpu_id as int];
        assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(target_cpu_id as int, CpuU { state: CpuState::Idle, op: CpuOpState::Idle, ..target_cpu }), i => {
            if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); }
        });
        assert_maps_equal!(post_u.ctn_mp, pre_u.ctn_mp,
            c => { if pre.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_user_projection_at(post, c); } });
    }
    assert(post_u.thrd_mp == pre_u.thrd_mp && post_u.edp_mp == pre_u.edp_mp && post_u.prc_mp == pre_u.prc_mp) by {
        reveal(kernel_k_to_kernel_u); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post); kernel_process_maps_unchanged_implies_u_process_map(pre, post);
        assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, kernel_k_to_kernel_u(*pre).thrd_mp, t => {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); kernel_thread_projection_at(post, t); } thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t);
        });
    };
}

pub(super) proof fn kernel_cpu_went_off_fields_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId, flushed_default_pcid: bool)
    requires
        post.inv(),
        kernel_cpu_went_off_fields(pre, post, cpu_id, flushed_default_pcid),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u(),
    ensures
        kernel_u_cpu_went_off(kernel_k_to_kernel_u_unfolded(*pre), kernel_k_to_kernel_u_unfolded(*post), cpu_id, flushed_default_pcid),
{
    hide(kernel_k_to_kernel_u_unfolded);
    reveal(kernel_u_cpu_went_off); reveal(kernel_cpu_went_off_fields);
    kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_unfolded_implies_domains_and_scalars_from_k(post); kernel_cpu_user_projection_at(pre, cpu_id);
    let pre_u = kernel_k_to_kernel_u_unfolded(*pre);
    let post_u = kernel_k_to_kernel_u_unfolded(*post);
    let cpu = pre_u.cpu_arr[cpu_id as int];
    let container = pre_u.ctn_mp.spec_index(cpu.owning_ctn);
    let k_cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    assert_maps_equal!(post_u.cpu_tlb, cpu_tlb_after_cpu_went_off(pre_u.cpu_tlb, cpu_id, flushed_default_pcid), key => {});
    kernel_container_user_projection_at(pre, k_cpu.owning_ctn);
    if let Some(t) = k_cpu.current_thrd { kernel_thread_user_projection_at(pre, t); kernel_process_user_projection_at(pre, k_cpu.current_prc.unwrap()); }
    assert(container.cpu_offline_requests.len() == NUM_CPUS) by { reveal(cpu_offline_requests_of); };
    assert(post_u.iommu_root_table == pre_u.iommu_root_table) by { reveal(IommuRootTable::to_u); };
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, state: CpuState::Off, op: CpuOpState::Off, current_prc: None, current_thrd: None, ..cpu }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_user_projection_at(pre, i as usize); kernel_cpu_user_projection_at(post, i as usize); }
    });
    kernel_endpoint_nonlock_fields_and_locks_unchanged_implies_u_endpoint_map(pre, post);
    kernel_process_nonlock_fields_and_locks_unchanged_implies_u_process_map(pre, post);
    kernel_cpu_went_off_fields_implies_u_container_map(pre, post, cpu_id, flushed_default_pcid);
    kernel_cpu_went_off_fields_implies_u_thread_map(pre, post, cpu_id, flushed_default_pcid);
}

pub(super) proof fn kernel_process_added_implies_u_neq(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr)
    requires kernel_process_added(pre, post, prc_ptr),
    ensures
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{ reveal(kernel_process_added); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); }

pub proof fn kernel_process_4k_mapping_changed_implies_u_neq(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, pagetable_ptr: RwLockPageTableRoot, va: VAddr)
    requires kernel_process_4k_mapping_changed(pre, post, prc_ptr, pagetable_ptr, va),
    ensures kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    assert(kernel_k_to_kernel_u(*pre).prc_mp.spec_index(prc_ptr).pt.unwrap().mapping_4k.dom().contains(va) != kernel_k_to_kernel_u(*post).prc_mp.spec_index(prc_ptr).pt.unwrap().mapping_4k.dom().contains(va)) by {
        reveal(kernel_process_4k_mapping_changed); kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(post, prc_ptr);
    };
}

/// A section that changes only cpu state, TLBs, needflush flags, and page-table ghost state that keeps every table's lock
/// mode and mappings changes only the TLB projection.
pub proof fn kernel_cpu_tlb_updated_implies_u_step(pre: &KernelK, post: &KernelK)
    requires
        process_objects_wf(post.prc_mp),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_tlb: post.cpu_tlb, pcid_needflush: post.pcid_needflush, pt_mp: post.pt_mp, pt_lower: post.pt_lower, cpu_op: post.cpu_op, ..*pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        forall|cpu: CpuId| #![trigger post.cpu_arr.spec_index(cpu)] index_valid(NUM_CPUS, cpu) ==>
            post.cpu_arr.spec_index(cpu).value.locking_thread() == pre.cpu_arr.spec_index(cpu).value.locking_thread(),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(pt)] pre.pt_mp.dom().contains(pt) ==> {
            &&& post.pt_mp.spec_index(pt).locking_thread() == pre.pt_mp.spec_index(pt).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_1g()
            &&& post.pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).lower.pt_window_locks
        },
    ensures
        kernel_k_to_kernel_u(*post) == (KernelU { cpu_tlb: cpu_tlb_to_u(*post), ..kernel_k_to_kernel_u(*pre) }),
{
    reveal(kernel_cpu_nonlock_fields_unchanged); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); }
    });
    kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// A section that changes only cpu state, TLBs, needflush flags, and page-table ghost state that keeps every table's lock
/// mode and mappings, and at most replaces the TLB entry of cpu `c` for `pcid` by what `c` may cache under `pcid` with `pre`'s
/// page tables, is that flush in the projection whenever the projection changes.
pub proof fn kernel_cpu_tlb_pcid_flushed_implies_u_step(pre: &KernelK, post: &KernelK, c: CpuId, pcid: Pcid, flushed: bool)
    requires
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_tlb: post.cpu_tlb, pcid_needflush: post.pcid_needflush, pt_mp: post.pt_mp, pt_lower: post.pt_lower, cpu_op: post.cpu_op, ..*pre }),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr),
        forall|cpu: CpuId| #![trigger post.cpu_arr.spec_index(cpu)] index_valid(NUM_CPUS, cpu) ==> post.cpu_arr.spec_index(cpu).value.locking_thread() == pre.cpu_arr.spec_index(cpu).value.locking_thread(),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|pt: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(pt)] pre.pt_mp.dom().contains(pt) ==> {
            &&& post.pt_mp.spec_index(pt).locking_thread() == pre.pt_mp.spec_index(pt).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_4k()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_2m()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).mapping_1g()
            &&& post.pt_mp.spec_index(pt).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pt).view().higher.pci.mapping_counts()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).lower.pt_window_locks
        },
        index_valid(NUM_CPUS, c),
        post.cpu_tlb.view() == if flushed { pre.cpu_tlb.view().insert((c, pcid), post.cpu_tlb.spec_index((c, pcid))) } else { pre.cpu_tlb.view() },
        (KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, ..*post }).inv(),
        flushed ==> cpu_tlb_subset_of_cacheable(KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, ..*post }, c, pcid, post.cpu_tlb.spec_index((c, pcid)), post.cpu_tlb.structure_cache((c, pcid))),
        pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, c, pcid),
        pcid_valid(pcid) ==> post.pcid_needflush.spec_index(c, pcid).view().needflush == !flushed,
    ensures
        kernel_k_to_kernel_u(*post) == (KernelU { cpu_tlb: cpu_tlb_to_u(*post), ..kernel_k_to_kernel_u(*pre) }),
        (kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*post)) == (cpu_tlb_to_u(*pre) == cpu_tlb_to_u(*post)),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post) ==> kernel_u_cpu_tlb_pcid_flushed(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), pcid, None),
{
    kernel_cpu_tlb_updated_implies_u_step(pre, post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    if pre_u != post_u {
        reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kernel_cpu_nonlock_fields_unchanged);
        let mid = KernelK { pt_mp: pre.pt_mp, pt_lower: pre.pt_lower, ..*post };
        assert(post.cpu_tlb.view().dom().contains((c, pcid)) && (!pre_u.cpu_tlb.dom().contains((c, pcid)) || pre_u.cpu_tlb[(c, pcid)] != post_u.cpu_tlb[(c, pcid)])) by {
            if !post.cpu_tlb.view().dom().contains((c, pcid)) || pre_u.cpu_tlb.dom().contains((c, pcid)) && pre_u.cpu_tlb[(c, pcid)] == post_u.cpu_tlb[(c, pcid)] {
                assert_maps_equal!(pre_u.cpu_tlb, post_u.cpu_tlb, key => {});
            }
        };
        if flushed {
            kernel_cpu_tlb_updated_implies_u_step(pre, &mid); cpu_tlb_subset_of_cacheable_implies_cpu_tlb_subset_of_cacheable_u(&mid, c, pcid, post.cpu_tlb.spec_index((c, pcid)), post.cpu_tlb.structure_cache((c, pcid)));
        }
        assert_sets_equal!(post_u.cpu_tlb.dom().filter(|key: (CpuId, Pcid)| !pre_u.cpu_tlb.dom().contains(key) || pre_u.cpu_tlb[key] != post_u.cpu_tlb[key]), set![(c, pcid)]);
    }
}

pub proof fn kernel_container_quota_4k_changed_implies_u_step(pre: &KernelK, post: &KernelK, container: RwLockContainerPtr, delta: int)
    requires
        kernel_container_quota_4k_changed(pre, post, container, delta),
        delta > 0,
    ensures
        kernel_k_to_kernel_u(*pre).ctn_mp.dom().contains(container),
        kernel_k_to_kernel_u(*post).ctn_mp[container].quota_4k as int == kernel_k_to_kernel_u(*pre).ctn_mp[container].quota_4k as int + delta,
        kernel_k_to_kernel_u(*post) == (KernelU {
            ctn_mp: kernel_k_to_kernel_u(*pre).ctn_mp.insert(container, ContainerU {
                quota_4k: (kernel_k_to_kernel_u(*pre).ctn_mp[container].quota_4k as int + delta) as usize,
                ..kernel_k_to_kernel_u(*pre).ctn_mp[container]
            }), ..kernel_k_to_kernel_u(*pre)
        }),
{
    reveal(kernel_container_quota_4k_changed); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); reveal(kernel_thread_nonlock_fields_unchanged);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    if pre.ctn_mp.dom().contains(container) { kernel_container_projection_at(pre, container); } if post.ctn_mp.dom().contains(container) { kernel_container_projection_at(post, container); }
    assert_maps_equal!(after.ctn_mp, before.ctn_mp.insert(container, ContainerU {
        quota_4k: (before.ctn_mp[container].quota_4k as int + delta) as usize, ..before.ctn_mp[container]
    }), c => { if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); } if post.ctn_mp.dom().contains(c) { kernel_container_projection_at(post, c); } });
    assert_maps_equal!(after.thrd_mp, before.thrd_mp, t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
    });
    assert_seqs_equal!(after.cpu_arr == before.cpu_arr, i => { if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); } });
    assert_maps_equal!(after.prc_mp, before.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
    });
    assert_maps_equal!(after.edp_mp, before.edp_mp, p => {
        if pre.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(pre, p); } if post.edp_mp.dom().contains(p) { kernel_endpoint_projection_at(post, p); }
    });
}

/// Clearing one present 4K entry and replacing one thread's progress removes that VA from the
/// owning process's user mapping and changes only that thread's progress.
pub proof fn kernel_pagetable_4k_present_cleared_and_progress_changed_implies_u_step(pre: &KernelK, post: &KernelK, pagetable: RwLockPageTableRoot, va: VAddr, thrd_ptr: RwLockThreadPtr)
    requires
        process_objects_wf(post.prc_mp),
        process_objects_wf(pre.prc_mp),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        pre.pt_mp.dom().contains(pagetable),
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, thrd_mp: post.thrd_mp, ..*pre }),
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable, post.pt_lower.view().spec_index(pagetable)),
        post.pt_mp.spec_index(pagetable).locking_thread() == pre.pt_mp.spec_index(pagetable).locking_thread(),
        post.pt_mp.spec_index(pagetable).view().higher.prc_ptr == pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().dom().contains(va),
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k()[va].present,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k().insert(va, MapEntry { present: false, ..whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_4k()[va] }),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).mapping_1g(),
        post.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable).view().higher.pci.mapping_counts(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable).lower.pt_window_locks,
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        !pre.prc_mp.spec_index(pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr).view().zombie,
    ensures
        {
            let before = kernel_k_to_kernel_u(*pre);
            let process = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
            &&& before.prc_mp.dom().contains(process)
            &&& before.prc_mp[process].pt is Some
            &&& before.prc_mp[process].pt->Some_0.mapping_4k.dom().contains(va)
            &&& before.thrd_mp.dom().contains(thrd_ptr)
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                prc_mp: before.prc_mp.insert(process, ProcessU {
                    pt: Some(PageTableU { mapping_4k: before.prc_mp[process].pt->Some_0.mapping_4k.remove(va), ..before.prc_mp[process].pt->Some_0 }),
                    ..before.prc_mp[process]
                }),
                thrd_mp: before.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..before.thrd_mp[thrd_ptr] }),
                ..before
            })
        },
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post); process_pagetable_wf_pagetable_at(pre.prc_mp, pre.pt_mp, pagetable);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    let process = pre.pt_mp.spec_index(pagetable).view().higher.prc_ptr;
    if pre.prc_mp.dom().contains(process) { kernel_process_projection_at(pre, process); } if post.prc_mp.dom().contains(process) { kernel_process_projection_at(post, process); }
    process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, process); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, process);
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    assert_maps_equal!(after.prc_mp[process].pt->Some_0.mapping_4k, before.prc_mp[process].pt->Some_0.mapping_4k.remove(va), a => {});
    assert_maps_equal!(after.prc_mp, before.prc_mp.insert(process, ProcessU {
        pt: Some(PageTableU { mapping_4k: before.prc_mp[process].pt->Some_0.mapping_4k.remove(va), ..before.prc_mp[process].pt->Some_0 }),
        ..before.prc_mp[process]
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); });
    assert_maps_equal!(after.thrd_mp, before.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..before.thrd_mp[thrd_ptr] }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); } else {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); }
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Clearing one present 4K entry of an IOMMU table removes that IOVA from the owning process's user IOMMU mapping and
/// changes nothing else in the complete projection.
pub proof fn kernel_iommu_table_4k_present_cleared_implies_u_step(pre: &KernelK, post: &KernelK, iommu_table: RwLockPageTableRoot, iova: VAddr)
    requires
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        pre.it_mp.dom().contains(iommu_table),
        *post == (KernelK { it_mp: post.it_mp, ..*pre }),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table),
        post.it_mp.spec_index(iommu_table).locking_thread() == pre.it_mp.spec_index(iommu_table).locking_thread(),
        post.it_mp.spec_index(iommu_table).view().prc_ptr == pre.it_mp.spec_index(iommu_table).view().prc_ptr,
        pre.it_mp.spec_index(iommu_table).view().mapping_4k().dom().contains(iova),
        pre.it_mp.spec_index(iommu_table).view().mapping_4k()[iova].present,
        post.it_mp.spec_index(iommu_table).view().mapping_4k() == pre.it_mp.spec_index(iommu_table).view().mapping_4k().insert(iova, MapEntry { present: false, ..pre.it_mp.spec_index(iommu_table).view().mapping_4k()[iova] }),
        post.it_mp.spec_index(iommu_table).view().did == pre.it_mp.spec_index(iommu_table).view().did,
        !pre.prc_mp.spec_index(pre.it_mp.spec_index(iommu_table).view().prc_ptr).view().zombie,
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
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    let process = pre.it_mp.spec_index(iommu_table).view().prc_ptr;
    kernel_process_projection_at(pre, process); kernel_process_projection_at(post, process);
    assert_maps_equal!(after.prc_mp[process].it->Some_0.mapping_4k, before.prc_mp[process].it->Some_0.mapping_4k.remove(iova), a => {});
    assert_maps_equal!(after.prc_mp, before.prc_mp.insert(process, ProcessU {
        it: Some(PageTableU { mapping_4k: before.prc_mp[process].it->Some_0.mapping_4k.remove(iova), ..before.prc_mp[process].it->Some_0 }),
        ..before.prc_mp[process]
    }), p => { if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } });
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post);
    kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
    assert(!after.prc_mp[process].it->Some_0.mapping_4k.dom().contains(iova));
}

/// Replacing one thread's progress changes only that thread's progress in the complete projection.
pub proof fn kernel_thread_syscall_progress_changed_implies_u_step(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr)
    requires
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*pre).thrd_mp.dom().contains(thrd_ptr),
        kernel_k_to_kernel_u(*post) == (KernelU {
            thrd_mp: kernel_k_to_kernel_u(*pre).thrd_mp.insert(thrd_ptr, ThreadU {
                syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr]
            }),
            ..kernel_k_to_kernel_u(*pre)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(after.thrd_mp, before.thrd_mp.insert(thrd_ptr, ThreadU {
        syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..before.thrd_mp[thrd_ptr]
    }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
        else { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Replacing one thread's pager endpoint changes only that thread's pager endpoint in the complete projection.
pub proof fn kernel_thread_pager_endpoint_changed_implies_u_step(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr)
    requires
        *post == (KernelK { thrd_mp: post.thrd_mp, ..*pre }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { pager_edp_idx: post.thrd_mp.spec_index(thrd_ptr).view().pager_edp_idx, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(thrd_ptr).locking_thread(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
    ensures
        kernel_k_to_kernel_u(*pre).thrd_mp.dom().contains(thrd_ptr),
        kernel_k_to_kernel_u(*post) == (KernelU {
            thrd_mp: kernel_k_to_kernel_u(*pre).thrd_mp.insert(thrd_ptr, ThreadU {
                pager_edp_idx: post.thrd_mp.spec_index(thrd_ptr).view().pager_edp_idx, ..kernel_k_to_kernel_u(*pre).thrd_mp[thrd_ptr]
            }),
            ..kernel_k_to_kernel_u(*pre)
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let before = kernel_k_to_kernel_u(*pre);
    let after = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(after.thrd_mp, before.thrd_mp.insert(thrd_ptr, ThreadU {
        pager_edp_idx: post.thrd_mp.spec_index(thrd_ptr).view().pager_edp_idx, ..before.thrd_mp[thrd_ptr]
    }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
        else { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// A section that changes only one thread's quota, temporary cache, and progress plus the
/// kernel-only structure of one pagetable changes only that thread's quota and progress and,
/// for a visible process, that pagetable's window locks in the complete projection. `lctx` is
/// aligned with `post` and write-holds the cpu, thread, and pagetable across the section.
pub proof fn kernel_thread_quota_4k_and_progress_changed_implies_u_step(pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, pagetable_ptr: RwLockPageTableRoot)
    requires
        process_objects_wf(pre.prc_mp),
        process_cpu_wf(pre.prc_mp, pre.cpu_arr),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(post, lctx),
        pre.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        pre.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
            temp_allc_cache_4k: post.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress,
            ..pre.thrd_mp.spec_index(thrd_ptr).view()
        }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, post.pt_lower.view().spec_index(pagetable_ptr)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g(),
        post.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            &&& pre_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: lctx.cpu_id() })
            &&& pre_u.cpu_arr[cpu_id as int].current_thrd == pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
            &&& pre_u.thrd_mp.dom().contains(thrd_ptr)
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).lock_state is WriteLocked
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).owning_prc == thread.owning_prc
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).quota_4k == thread.quota_4k
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).syscall_progress == thread.syscall_progress.view()
            &&& pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr) ==> {
                &&& pre_u.prc_mp.dom().contains(prc_ptr)
                &&& process.pt is Some
                &&& process.pt->Some_0.lock_state is WriteLocked
            }
        }),
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let owner = pre.pt_mp.spec_index(pagetable_ptr).view().higher.prc_ptr;
            kernel_k_to_kernel_u(*post) == (KernelU {
                thrd_mp: pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
                    quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
                    syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
                    ..pre_u.thrd_mp.spec_index(thrd_ptr)
                }),
                prc_mp: if pre_u.prc_mp.dom().contains(owner) && pre_u.prc_mp[owner].pt is Some {
                    pre_u.prc_mp.insert(owner, ProcessU {
                        pt: Some(PageTableU {
                            pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, ..pre_u.prc_mp[owner].pt->Some_0
                        }),
                        ..pre_u.prc_mp[owner]
                    })
                } else { pre_u.prc_mp },
                ..pre_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    pre.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    post.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr);
    pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr);
    post.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr);
    kernel_cpu_projection_at(pre, cpu_id); kernel_cpu_projection_at(post, cpu_id);
    if pre.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(pre, prc_ptr); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    assert(pre.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    assert(pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr)
        ==> pre.prc_mp.dom().contains(prc_ptr) && !pre.prc_mp.spec_index(prc_ptr).view().zombie && pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr) by {
        reveal(process_cpu_wf); reveal(process_objects_wf);
    };
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_container_maps_unchanged_implies_u_container_map(pre, post);
    let owner = pre.pt_mp.spec_index(pagetable_ptr).view().higher.prc_ptr;
    if pre_u.prc_mp.dom().contains(owner) && pre_u.prc_mp[owner].pt is Some {
        assert(pre.prc_mp.spec_index(owner).view().pt_ptr == pagetable_ptr) by { reveal(process_pagetable_wf); };
        assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(owner, ProcessU {
            pt: Some(PageTableU { pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, ..pre_u.prc_mp[owner].pt->Some_0 }),
            ..pre_u.prc_mp[owner]
        }), p => {
            if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p);
        });
    } else {
        assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp, p => {
            if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); } process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p);
        });
    }
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k,
        syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
        ..pre_u.thrd_mp.spec_index(thrd_ptr)
    }), t => {
        if t != thrd_ptr && pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); }
        else { if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } }
    });
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Setting the cpu, thread, and pagetable lock modes to the thread's mode and replacing the
/// thread's progress changes only those three projections. `lctx` is aligned with `pre`; the
/// objects it write-holds project as write-locked before the section.
pub proof fn kernel_cpu_thread_pagetable_lock_states_and_progress_changed_implies_u_step(pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, pagetable_ptr: RwLockPageTableRoot)
    requires
        process_objects_wf(pre.prc_mp),
        process_cpu_wf(pre.prc_mp, pre.cpu_arr),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, ..*pre }),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        post.cpu_arr.spec_index(cpu_id).value.lock_state_u() == post.thrd_mp.spec_index(thrd_ptr).lock_state_u(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr),
        post.pt_mp.spec_index(pagetable_ptr).view().higher == pre.pt_mp.spec_index(pagetable_ptr).view().higher,
        post.pt_mp.spec_index(pagetable_ptr).lock_state_u() == post.thrd_mp.spec_index(thrd_ptr).lock_state_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            &&& pre_u.thrd_mp.dom().contains(thrd_ptr)
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).owning_prc == thread.owning_prc
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).syscall_progress == thread.syscall_progress.view()
            &&& pre_u.prc_mp.dom().contains(prc_ptr)
            &&& process.pt is Some
            &&& typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write) ==> pre_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: lctx.cpu_id() })
            &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write) ==> pre_u.thrd_mp.spec_index(thrd_ptr).lock_state is WriteLocked
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write) ==> process.pt->Some_0.lock_state is WriteLocked
            &&& pre_u.cpu_arr[cpu_id as int].lock_state == pre.cpu_arr.spec_index(cpu_id).value.lock_state_u()
            &&& pre_u.cpu_arr[cpu_id as int].state == pre.cpu_arr.spec_index(cpu_id).view().view().view().state
            &&& pre_u.cpu_arr[cpu_id as int].current_thrd == pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).lock_state == pre.thrd_mp.spec_index(thrd_ptr).lock_state_u()
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).being_killed == pre.thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).quota_4k == thread.quota_4k
            &&& process.pt->Some_0.lock_state == pre.pt_mp.spec_index(pagetable_ptr).lock_state_u()
            &&& process.pt->Some_0.mapping_4k.dom().subset_of(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k().dom())
            &&& process.pt->Some_0.mapping_2m.dom().subset_of(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m().dom())
            &&& process.pt->Some_0.mapping_1g.dom().subset_of(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g().dom())
        }),
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let lock_state = post.thrd_mp.spec_index(thrd_ptr).lock_state_u();
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state, op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }),
                thrd_mp: pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
                    lock_state, syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp.spec_index(thrd_ptr)
                }),
                prc_mp: pre_u.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { lock_state, ..process.pt->Some_0 }), ..process }),
                ..pre_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let lock_state = post.thrd_mp.spec_index(thrd_ptr).lock_state_u();
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    kernel_cpu_projection_at(pre, cpu_id);
    if pre.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(pre, prc_ptr); } if post.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(post, prc_ptr); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    assert(pre.prc_mp.dom().contains(prc_ptr) && !pre.prc_mp.spec_index(prc_ptr).view().zombie && pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr) by {
        reveal(process_cpu_wf); reveal(process_objects_wf);
    };
    assert(typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write) ==> pre.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    if typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write) { pre.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr); }
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write) { pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr); }
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state, op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { lock_state, ..process.pt->Some_0 }), ..process }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(process_pagetable_wf);
    });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state, syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp.spec_index(thrd_ptr)
    }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); } else {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t);
        }
    });
    kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Setting the cpu, thread, and write-held pagetable lock modes to the thread's mode, replacing the thread's progress, and locking or
/// unlocking windows of the pagetable changes only those projections and the table's window locks. `lctx` is aligned with `pre`; the
/// objects it write-holds project as write-locked before the section.
pub proof fn kernel_cpu_thread_pagetable_window_lock_states_and_progress_changed_implies_u_step(pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr,
    pagetable_ptr: RwLockPageTableRoot)
    requires
        process_objects_wf(pre.prc_mp),
        process_cpu_wf(pre.prc_mp, pre.cpu_arr),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..*pre }),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, post.pt_lower.view().spec_index(pagetable_ptr)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g(),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        post.cpu_arr.spec_index(cpu_id).value.lock_state_u() == post.thrd_mp.spec_index(thrd_ptr).lock_state_u(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view() }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr),
        post.pt_mp.spec_index(pagetable_ptr).view().higher == pre.pt_mp.spec_index(pagetable_ptr).view().higher,
        post.pt_mp.spec_index(pagetable_ptr).lock_state_u() == post.thrd_mp.spec_index(thrd_ptr).lock_state_u(),
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            &&& pre_u.thrd_mp.dom().contains(thrd_ptr)
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).owning_prc == thread.owning_prc
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).syscall_progress == thread.syscall_progress.view()
            &&& pre_u.prc_mp.dom().contains(prc_ptr)
            &&& process.pt is Some
            &&& typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write) ==> pre_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: lctx.cpu_id() })
            &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write) ==> pre_u.thrd_mp.spec_index(thrd_ptr).lock_state is WriteLocked
            &&& typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write) ==> process.pt->Some_0.lock_state is WriteLocked
            &&& pre_u.cpu_arr[cpu_id as int].lock_state == pre.cpu_arr.spec_index(cpu_id).value.lock_state_u()
            &&& pre_u.cpu_arr[cpu_id as int].state == pre.cpu_arr.spec_index(cpu_id).view().view().view().state
            &&& pre_u.cpu_arr[cpu_id as int].current_thrd == pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).lock_state == pre.thrd_mp.spec_index(thrd_ptr).lock_state_u()
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).being_killed == pre.thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).quota_4k == thread.quota_4k
            &&& process.pt->Some_0.lock_state == pre.pt_mp.spec_index(pagetable_ptr).lock_state_u()
            &&& process.pt->Some_0.mapping_4k.dom().subset_of(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k().dom())
            &&& process.pt->Some_0.mapping_2m.dom().subset_of(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m().dom())
            &&& process.pt->Some_0.mapping_1g.dom().subset_of(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g().dom())
        }),
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let lock_state = post.thrd_mp.spec_index(thrd_ptr).lock_state_u();
            let process = pre_u.prc_mp.spec_index(prc_ptr);
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state, op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }),
                thrd_mp: pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
                    lock_state, syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp.spec_index(thrd_ptr)
                }),
                prc_mp: pre_u.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU {
                    lock_state, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, ..process.pt->Some_0
                }), ..process }),
                ..pre_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let lock_state = post.thrd_mp.spec_index(thrd_ptr).lock_state_u();
    let process = pre_u.prc_mp.spec_index(prc_ptr);
    kernel_cpu_projection_at(pre, cpu_id);
    if pre.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(pre, prc_ptr); } if post.prc_mp.dom().contains(prc_ptr) { kernel_process_projection_at(post, prc_ptr); }
    if pre.thrd_mp.dom().contains(thrd_ptr) { kernel_thread_projection_at(pre, thrd_ptr); }
    assert(pre.prc_mp.dom().contains(prc_ptr) && !pre.prc_mp.spec_index(prc_ptr).view().zombie && pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr) by {
        reveal(process_cpu_wf); reveal(process_objects_wf);
    };
    assert(typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write) ==> pre.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    if typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write) { pre.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr); }
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write) { pre.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), pagetable_ptr); }
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state, op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU {
                    lock_state, pt_window_locks: whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, ..process.pt->Some_0
                }), ..process }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        reveal(process_pagetable_wf);
    });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU {
        lock_state, syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..pre_u.thrd_mp.spec_index(thrd_ptr)
    }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); } else {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t);
        }
    });
    kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Setting the lock modes of cpu `cpu_id` and its thread `thrd_ptr` to the thread's mode, with at most one pagetable
/// `table` whose payload and lock mode the section restored, changes only those two lock projections. `lctx` is aligned
/// with `pre`; the objects it write-holds project as write-locked before the section. The cpu's running state is `post`'s.
pub proof fn kernel_cpu_thread_lock_states_changed_implies_u_step(pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, table: Option<RwLockPageTableRoot>)
    requires
        typed_lock_maps_aligned(pre, lctx),
        index_valid(NUM_CPUS, cpu_id),
        *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, pt_mp: post.pt_mp, ..*pre }),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        post.cpu_arr.spec_index(cpu_id).view().view().view() == pre.cpu_arr.spec_index(cpu_id).view().view().view(),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        thread_cpu_wf(pre.thrd_mp, pre.cpu_arr),
        post.cpu_arr.spec_index(cpu_id).value.being_killed() == pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        post.cpu_arr.spec_index(cpu_id).value.lock_state_u() == post.thrd_mp.spec_index(thrd_ptr).lock_state_u(),
        pre.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == pre.thrd_mp.spec_index(thrd_ptr).view(),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        match table {
            Some(p) => {
                &&& post.pt_mp.unchanged_except(&pre.pt_mp, p)
                &&& post.pt_mp.spec_index(p).view().higher == pre.pt_mp.spec_index(p).view().higher
                &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
            },
            None => post.pt_mp == pre.pt_mp,
        },
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            &&& pre_u.thrd_mp.dom().contains(thrd_ptr)
            &&& pre_u.thrd_mp.spec_index(thrd_ptr).syscall_progress == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write) ==> pre_u.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: lctx.cpu_id() })
            &&& typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write) ==> pre_u.thrd_mp.spec_index(thrd_ptr).lock_state is WriteLocked
            &&& pre_u.cpu_arr[cpu_id as int].current_thrd == pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd
        }),
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let lock_state = post.thrd_mp.spec_index(thrd_ptr).lock_state_u();
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state, op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }),
                thrd_mp: pre_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state, ..pre_u.thrd_mp.spec_index(thrd_ptr) }),
                ..pre_u
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let pre_u = kernel_k_to_kernel_u(*pre);
    let post_u = kernel_k_to_kernel_u(*post);
    let lock_state = post.thrd_mp.spec_index(thrd_ptr).lock_state_u();
    kernel_cpu_projection_at(pre, cpu_id); kernel_thread_projection_at(pre, thrd_ptr);
    assert(typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write) ==> pre.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(lctx.thread_id())) by { reveal(LockedArray::typed_lock_map_aligned); };
    if typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write) { pre.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), thrd_ptr); }
    assert_seqs_equal!(post_u.cpu_arr == pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state, op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
    assert_maps_equal!(post_u.thrd_mp, pre_u.thrd_mp.insert(thrd_ptr, ThreadU { lock_state, ..pre_u.thrd_mp.spec_index(thrd_ptr) }), t => {
        if t != thrd_ptr && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t); kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); } else {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); } if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(post, t); } thread_cpu_wf_thread_at(pre.thrd_mp, pre.cpu_arr, t);
        }
    });
    assert_maps_equal!(pagetable_map_to_u(post.pt_mp, post.pt_lower.view()), pagetable_map_to_u(pre.pt_mp, pre.pt_lower.view()));
    assert_maps_equal!(post_u.prc_mp, pre_u.prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
    });
    kernel_container_maps_unchanged_implies_u_container_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Changing only the lock mode and running state of cpu `cpu_id`, with every non-lock field and every other user-visible
/// lock mode unchanged, changes only that cpu's lock and running-state projection.
pub proof fn kernel_cpu_lock_mode_changed_implies_u_step(pre: &KernelK, post: &KernelK, cpu_id: CpuId)
    requires
        index_valid(NUM_CPUS, cpu_id),
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp),
        post.irt.view().owners() == pre.irt.view().owners(),
        post.irt.view().iommu_roots() == pre.irt.view().iommu_roots(),
        post.cpu_tlb.view() == pre.cpu_tlb.view(),
        post.iommu_tlb.view() == pre.iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id),
        forall|i: CpuId| #![trigger post.cpu_op.view().view()[i as int]] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_op.view().view()[i as int] == pre.cpu_op.view().view()[i as int],
        (post.cpu_op.view().view()[cpu_id as int] is User) == (pre.cpu_op.view().view()[cpu_id as int] is User),
        forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)] pre.ctn_mp.dom().contains(p) ==> {
            &&& post.ctn_mp.spec_index(p).lock_state_u() == pre.ctn_mp.spec_index(p).lock_state_u()
            &&& post.ctn_mp.spec_index(p).write_owner_u() == pre.ctn_mp.spec_index(p).write_owner_u()
        },
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)] pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).lock_state_u() == pre.prc_mp.spec_index(p).lock_state_u()
        },
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)] pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).lock_state_u() == pre.pt_mp.spec_index(p).lock_state_u()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
        },
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)] pre.it_mp.dom().contains(p) ==> {
            &&& post.it_mp.spec_index(p).lock_state_u() == pre.it_mp.spec_index(p).lock_state_u()
        },
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)] pre.thrd_mp.dom().contains(p) ==> {
            &&& post.thrd_mp.spec_index(p).lock_state_u() == pre.thrd_mp.spec_index(p).lock_state_u()
        },
        forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)] pre.edp_mp.dom().contains(p) ==> {
            &&& post.edp_mp.spec_index(p).lock_state_u() == pre.edp_mp.spec_index(p).lock_state_u()
        },
    ensures
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post) == (KernelU {
                cpu_arr: pre_u.cpu_arr.update(cpu_id as int, CpuU { lock_state: post.cpu_arr.spec_index(cpu_id).value.lock_state_u(), op: post.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_arr[cpu_id as int] }),
                ..pre_u
            })
        }),
{
    let mid = KernelK { cpu_arr: pre.cpu_arr, cpu_op: pre.cpu_op, ..*post };
    assert({
        &&& kernel_cpu_process_thread_nonlock_fields_unchanged(pre, &mid)
        &&& kernel_container_nonlock_fields_and_quotas_unchanged(pre, &mid)
        &&& kernel_cpu_nonlock_fields_unchanged(mid.cpu_arr, post.cpu_arr)
    }) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
    kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(pre, &mid);
    kernel_cpu_lock_mode_changed_implies_u_cpu_array(&mid, post, cpu_id, post.cpu_arr.spec_index(cpu_id).value.lock_state_u());
    kernel_container_maps_unchanged_implies_u_container_map(&mid, post); kernel_process_maps_unchanged_implies_u_process_map(&mid, post);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(&mid, post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&mid); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_and_nonlock_fields_unchanged_implies_u_cpu_tlb_eq(pre, post); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, kernel_k_to_kernel_u(mid).thrd_mp, t => {
        if post.thrd_mp.dom().contains(t) { kernel_thread_projection_at(&mid, t); kernel_thread_projection_at(post, t); } thread_cpu_wf_thread_at(post.thrd_mp, post.cpu_arr, t);
    });
}

} // verus!
