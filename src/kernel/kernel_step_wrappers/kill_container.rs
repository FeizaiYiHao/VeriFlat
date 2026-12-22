use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal};
use crate::*;

verus! {
/// Freeing a page of the container `owner`, `origin` or one of its ancestors, to the 4K allocator `allc_ptr` of
/// `owner` while crediting that allocator's quota by one grows only the 4K quota of `owner` in the complete projection,
/// so the projection changes: the hidden leaf or table page that leaves `table` and the freed page are not projected,
/// and the window locks of `table` change only when it belongs to a zombie, whose tables the projection hides.
pub proof fn kernel_page_freed_to_owner_quota_implies_u_step(
    pre: &KernelK, post: &KernelK, iommu: bool, table: RwLockPageTableRoot, owner: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr, origin: RwLockContainerPtr,
)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, it_mp: post.it_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..*pre }),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && (iommu || p != table) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks,
        !iommu && whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks != whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).lower.pt_window_locks ==> {
            let zombie = pre.pt_mp.spec_index(table).view().higher.prc_ptr;
            &&& pre.prc_mp.dom().contains(zombie)
            &&& pre.prc_mp.spec_index(zombie).view().zombie
            &&& pre.prc_mp.spec_index(zombie).view().pt_ptr == table
        },
        !iommu ==> post.it_mp == pre.it_mp && post.pt_mp.unchanged_except(&pre.pt_mp, table) && post.pt_mp.spec_index(table).locking_thread() == pre.pt_mp.spec_index(table).locking_thread(),
        iommu ==> post.pt_mp == pre.pt_mp && post.it_mp.unchanged_except(&pre.it_mp, table) && post.it_mp.spec_index(table).locking_thread() == pre.it_mp.spec_index(table).locking_thread(),
        pre.ctn_mp.dom().contains(owner),
        pre.ctn_mp.dom().contains(origin),
        owner == origin || pre.ctn_mp.spec_index(origin).view().uppertree_seq.view().contains(owner),
        pre.ctn_mp.spec_index(owner).view_rodata().view().allc_ptr_4k == allc_ptr,
        pre.allc_4k_mp.dom().contains(allc_ptr),
        post.allc_4k_mp.dom() == pre.allc_4k_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_4k_mp.spec_index(a)]
            pre.allc_4k_mp.dom().contains(a) && a != allc_ptr ==> post.allc_4k_mp.spec_index(a).quota.view().view() == pre.allc_4k_mp.spec_index(a).quota.view().view(),
        post.allc_4k_mp.spec_index(allc_ptr).quota.view().view() == pre.allc_4k_mp.spec_index(allc_ptr).quota.view().view() + 1,
    ensures
        kernel_u_container_quota_4k_increased(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post), origin),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    let mid = KernelK { allc_4k_mp: pre.allc_4k_mp, ..*post };
    assert(kernel_container_nonlock_fields_and_quotas_unchanged(pre, &mid)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
    kernel_endpoint_nonlock_fields_unchanged_for_equal(pre.edp_mp, mid.edp_mp);
    assert(kernel_cpu_process_thread_nonlock_fields_unchanged(pre, &mid)) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    let zombie = if !iommu && whole_pagetable(post.pt_mp, post.pt_lower.view(), table).lower.pt_window_locks != whole_pagetable(pre.pt_mp, pre.pt_lower.view(), table).lower.pt_window_locks { Some(pre.pt_mp.spec_index(table).view().higher.prc_ptr) } else { None };
    kernel_lock_states_unchanged_except_tables_of_implies_u_eq(pre, &mid, zombie);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, owner);
    assert(kernel_container_quota_4k_changed(&mid, post, owner, 1)) by { reveal(kernel_container_quota_4k_changed); reveal(kernel_thread_nonlock_fields_unchanged); reveal(container_allocator_wf); };
    kernel_container_quota_4k_changed_implies_u_step(&mid, post, owner, 1);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_container_projection_at(pre, origin);
    let changed = a.ctn_mp.dom().filter(|c: RwLockContainerPtr| a.ctn_mp[c] != b.ctn_mp[c]);
    assert(changed =~= set![owner]);
    assert(b.ctn_mp.dom() == a.ctn_mp.dom());
    assert(kernel_u_container_quota_4k_increased(a, b, origin)) by { reveal(kernel_u_container_quota_4k_increased); };
}

/// Retiring the zombie root process `prc_ptr` of the container `ctn_ptr` drops it from the process projection and
/// from the container's processes, clears that container's zombie flag, and sets its 4K quota to the new quota of its 4K
/// allocator `allc_ptr`. Its tables leave their maps and the pages it frees are not projected; every remaining process
/// keeps its state and its tables.
pub proof fn kernel_zombie_root_process_retired_implies_u_step(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        process_objects_wf(pre.prc_mp),
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        *post == (KernelK { prc_mp: post.prc_mp, ctn_mp: post.ctn_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, it_mp: post.it_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..*pre }),
        post.prc_mp.dom() == pre.prc_mp.dom().remove(prc_ptr),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)] post.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p) == pre.prc_mp.spec_index(p),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) && c != ctn_ptr ==> post.ctn_mp.spec_index(c) == pre.ctn_mp.spec_index(c),
        post.ctn_mp.spec_index(ctn_ptr).view() == (Container { zombie: false, root_prc_removed: Ghost(true), ..pre.ctn_mp.spec_index(ctn_ptr).view() }),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost {
            owned_prcs: Ghost(pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().remove(prc_ptr)), ..pre.ctn_mp.spec_index(ctn_ptr).view_ghost() }),
        post.ctn_mp.spec_index(ctn_ptr).locking_thread() == pre.ctn_mp.spec_index(ctn_ptr).locking_thread(),
        post.ctn_mp.spec_index(ctn_ptr).write_owner_u() == pre.ctn_mp.spec_index(ctn_ptr).write_owner_u(),
        post.ctn_mp.spec_index(ctn_ptr).being_killed() == pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_4k_mp.spec_index(a)]
            pre.allc_4k_mp.dom().contains(a) && a != allc_ptr ==> post.allc_4k_mp.spec_index(a).quota.view() == pre.allc_4k_mp.spec_index(a).quota.view(),
        post.pt_mp.dom() == pre.pt_mp.dom().remove(pre.prc_mp.spec_index(prc_ptr).view().pt_ptr),
        forall|t: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(t)] post.pt_mp.dom().contains(t) ==> post.pt_mp.spec_index(t) == pre.pt_mp.spec_index(t) && post.pt_lower.view().spec_index(t) == pre.pt_lower.view().spec_index(t),
        post.it_mp.dom() == match pre.prc_mp.spec_index(prc_ptr).view().it_ptr { Some(it) => pre.it_mp.dom().remove(it), None => pre.it_mp.dom() },
        forall|t: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(t)] post.it_mp.dom().contains(t) ==> post.it_mp.spec_index(t) == pre.it_mp.spec_index(t),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let container = a.ctn_mp[ctn_ptr];
            &&& a.prc_mp.dom().contains(prc_ptr)
            &&& a.prc_mp[prc_ptr].owning_ctn == ctn_ptr
            &&& a.ctn_mp.dom().contains(ctn_ptr)
            &&& container.quota_4k == pre.allc_4k_mp.spec_index(allc_ptr).quota.view().view()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: a.ctn_mp.insert(ctn_ptr, ContainerU {
                    zombie: false, owned_prcs: container.owned_prcs.remove(prc_ptr), quota_4k: post.allc_4k_mp.spec_index(allc_ptr).quota.view().view(), ..container }),
                prc_mp: a.prc_mp.remove(prc_ptr),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let quota = post.allc_4k_mp.spec_index(allc_ptr).quota.view().view();
    kernel_process_projection_at(pre, prc_ptr);
    kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(post, ctn_ptr);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, ctn_ptr);
    let container = a.ctn_mp[ctn_ptr];
    assert_maps_equal!(b.ctn_mp, a.ctn_mp.insert(ctn_ptr, ContainerU { zombie: false, owned_prcs: container.owned_prcs.remove(prc_ptr), quota_4k: quota, ..container }), c => {
        if pre.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c);
            container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c);
        }
    });
    assert_maps_equal!(b.prc_mp, a.prc_mp.remove(prc_ptr), p => {
        if post.prc_mp.dom().contains(p) {
            kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p);
            if !pre.prc_mp.spec_index(p).view().zombie {
                process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, prc_ptr);
                if pre.prc_mp.spec_index(p).view().it_ptr is Some {
                    process_iommu_table_wf_process_at(pre.prc_mp, pre.it_mp, p); process_iommu_table_wf_process_at(pre.prc_mp, pre.it_mp, prc_ptr);
                }
            }
        }
    });
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_thread_map_unchanged_implies_u_thread_map(pre, post);
    kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}
}
