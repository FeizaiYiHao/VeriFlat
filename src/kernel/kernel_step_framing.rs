use vstd::prelude::*;
use crate::*;

verus! {
pub broadcast proof fn kernel_pagetable_nonlock_fields_unchanged_for_equal(pre_pt: PageTableLockedMap, pre_lower: PageTableLowerMap, post_pt: PageTableLockedMap, post_lower: PageTableLowerMap)
    requires
        pre_pt == post_pt,
        pre_lower == post_lower,
    ensures #[trigger] kernel_pagetable_nonlock_fields_unchanged(pre_pt, pre_lower, post_pt, post_lower),
{ reveal(kernel_pagetable_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_pagetable_nonlock_fields_unchanged_transitive(pre_pt: PageTableLockedMap, pre_lower: PageTableLowerMap, middle_pt: PageTableLockedMap, middle_lower: PageTableLowerMap, post_pt: PageTableLockedMap, post_lower: PageTableLowerMap)
    requires
        #[trigger] kernel_pagetable_nonlock_fields_unchanged(pre_pt, pre_lower, middle_pt, middle_lower),
        #[trigger] kernel_pagetable_nonlock_fields_unchanged(middle_pt, middle_lower, post_pt, post_lower),
    ensures
        kernel_pagetable_nonlock_fields_unchanged(pre_pt, pre_lower, post_pt, post_lower),
{ reveal(kernel_pagetable_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_iommu_table_nonlock_fields_unchanged_for_equal(pre: IommuTableLockedMap, post: IommuTableLockedMap)
    requires pre == post,
    ensures #[trigger] kernel_iommu_table_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_iommu_table_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_iommu_table_nonlock_fields_unchanged_transitive(pre: IommuTableLockedMap, middle: IommuTableLockedMap, post: IommuTableLockedMap)
    requires
        #[trigger] kernel_iommu_table_nonlock_fields_unchanged(pre, middle),
        #[trigger] kernel_iommu_table_nonlock_fields_unchanged(middle, post),
    ensures
        kernel_iommu_table_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_iommu_table_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_cpu_nonlock_fields_unchanged_for_equal(pre: CpuLockedArray, post: CpuLockedArray)
    requires pre == post,
    ensures #[trigger] kernel_cpu_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_cpu_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_cpu_nonlock_fields_unchanged_transitive(pre: CpuLockedArray, middle: CpuLockedArray, post: CpuLockedArray)
    requires
        #[trigger] kernel_cpu_nonlock_fields_unchanged(pre, middle),
        #[trigger] kernel_cpu_nonlock_fields_unchanged(middle, post),
    ensures
        kernel_cpu_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_cpu_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_process_nonlock_fields_unchanged_for_equal(pre: ProcessLockedMap, post: ProcessLockedMap)
    requires pre == post,
    ensures #[trigger] kernel_process_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_process_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_process_nonlock_fields_unchanged_transitive(pre: ProcessLockedMap, middle: ProcessLockedMap, post: ProcessLockedMap)
    requires
        #[trigger] kernel_process_nonlock_fields_unchanged(pre, middle),
        #[trigger] kernel_process_nonlock_fields_unchanged(middle, post),
    ensures
        kernel_process_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_process_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_thread_nonlock_fields_unchanged_for_equal(pre: ThreadLockedMap, post: ThreadLockedMap)
    requires pre == post,
    ensures #[trigger] kernel_thread_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_thread_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_thread_nonlock_fields_unchanged_transitive(pre: ThreadLockedMap, middle: ThreadLockedMap, post: ThreadLockedMap)
    requires
        #[trigger] kernel_thread_nonlock_fields_unchanged(pre, middle),
        #[trigger] kernel_thread_nonlock_fields_unchanged(middle, post),
    ensures
        kernel_thread_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_thread_nonlock_fields_unchanged); }

pub broadcast group group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive {
    kernel_pagetable_nonlock_fields_unchanged_for_equal,
    kernel_pagetable_nonlock_fields_unchanged_transitive,
    kernel_iommu_table_nonlock_fields_unchanged_for_equal,
    kernel_iommu_table_nonlock_fields_unchanged_transitive,
    kernel_cpu_nonlock_fields_unchanged_for_equal,
    kernel_cpu_nonlock_fields_unchanged_transitive,
    kernel_process_nonlock_fields_unchanged_for_equal,
    kernel_process_nonlock_fields_unchanged_transitive,
    kernel_thread_nonlock_fields_unchanged_for_equal,
    kernel_thread_nonlock_fields_unchanged_transitive,
}

pub broadcast proof fn kernel_endpoint_nonlock_fields_unchanged_for_equal(pre: EndpointLockedMap, post: EndpointLockedMap)
    requires pre == post,
    ensures #[trigger] kernel_endpoint_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_endpoint_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_endpoint_nonlock_fields_unchanged_transitive(pre: EndpointLockedMap, middle: EndpointLockedMap, post: EndpointLockedMap)
    requires
        #[trigger] kernel_endpoint_nonlock_fields_unchanged(pre, middle),
        #[trigger] kernel_endpoint_nonlock_fields_unchanged(middle, post),
    ensures kernel_endpoint_nonlock_fields_unchanged(pre, post),
{ reveal(kernel_endpoint_nonlock_fields_unchanged); }

pub broadcast group group_kernel_endpoint_nonlock_fields_unchanged_transitive {
    kernel_endpoint_nonlock_fields_unchanged_for_equal,
    kernel_endpoint_nonlock_fields_unchanged_transitive,
}

pub broadcast proof fn kernel_cpu_process_thread_nonlock_fields_unchanged_for_equal(pre: &KernelK, post: &KernelK)
    requires *pre == *post,
    ensures #[trigger] kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
{ broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_container_nonlock_fields_and_quotas_unchanged_for_equal(pre: &KernelK, post: &KernelK)
    requires
        pre.ctn_mp == post.ctn_mp,
        pre.sched_mp == post.sched_mp,
        pre.pcid_allc_mp == post.pcid_allc_mp,
        pre.allc_4k_mp == post.allc_4k_mp,
        pre.allc_2m_mp == post.allc_2m_mp,
        pre.allc_1g_mp == post.allc_1g_mp,
        pre.cpu_set_mp == post.cpu_set_mp,
        pre.cpu_offline_mp == post.cpu_offline_mp,
    ensures #[trigger] kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
{ reveal(kernel_container_nonlock_fields_and_quotas_unchanged); }

pub proof fn kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(steps: &KernelSteps, krnl: &KernelK)
    requires steps.snapshot_k() == *krnl,
    ensures
        kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl),
        kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().ep_mp, krnl.ep_mp),
        kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
{
    broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive, group_kernel_endpoint_nonlock_fields_unchanged_transitive;
    reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
}

pub broadcast proof fn kernel_cpu_process_thread_nonlock_fields_unchanged_transitive(pre: &KernelK, middle: &KernelK, post: &KernelK)
    requires
        #[trigger] kernel_cpu_process_thread_nonlock_fields_unchanged(pre, middle),
        #[trigger] kernel_cpu_process_thread_nonlock_fields_unchanged(middle, post),
    ensures
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
{ broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); }

pub broadcast proof fn kernel_container_nonlock_fields_and_quotas_unchanged_transitive(pre: &KernelK, middle: &KernelK, post: &KernelK)
    requires
        #[trigger] kernel_container_nonlock_fields_and_quotas_unchanged(pre, middle),
        #[trigger] kernel_container_nonlock_fields_and_quotas_unchanged(middle, post),
    ensures
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
{ reveal(kernel_container_nonlock_fields_and_quotas_unchanged); }
} // verus!
