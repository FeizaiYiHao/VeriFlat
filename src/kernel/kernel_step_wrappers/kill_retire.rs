use vstd::prelude::*;
use crate::*;

verus! {
/// Retiring the zombie process `prc_ptr`, whose parent is `parent_ptr`, drops it from the process projection, from
/// its parent's children, and from its ancestors' subtrees, drops it from the processes of its container `ctn_ptr`,
/// and credits the 4K quota of the killer's process `killer_prc_ptr` in the same container, otherwise that container's 4K
/// allocator `allc_ptr`. Its tables leave their maps and the pages it frees are not projected; every remaining process keeps
/// its tables. The projected 4K quota of the killer's process is its concrete one.
pub proof fn kernel_zombie_process_retired_implies_u_step(
    pre: &KernelK, post: &KernelK, killer_prc_ptr: RwLockProcessPtr, prc_ptr: RwLockProcessPtr, parent_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        process_objects_wf(pre.prc_mp),
        pre.prc_mp.dom().contains(killer_prc_ptr),
        killer_prc_ptr != prc_ptr,
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().parent == Some(parent_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().uppertree_seq.view().contains(parent_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        *post == (KernelK { prc_mp: post.prc_mp, ctn_mp: post.ctn_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, it_mp: post.it_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..*pre }),
        post.prc_mp.dom() == pre.prc_mp.dom().remove(prc_ptr),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)] post.prc_mp.dom().contains(p) ==> {
            let old_p = pre.prc_mp.spec_index(p);
            let new_p = post.prc_mp.spec_index(p);
            &&& new_p.view() == (Process {
                children: if p == parent_ptr { new_p.view().children } else { old_p.view().children },
                quota_4k: if p == killer_prc_ptr && pre.prc_mp.spec_index(killer_prc_ptr).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn { new_p.view().quota_4k } else { old_p.view().quota_4k },
                ..old_p.view()
            })
            &&& new_p.view_ghost() == if pre.prc_mp.spec_index(prc_ptr).view().uppertree_seq.view().contains(p) {
                ProcessGhost { subtree_set: Ghost(old_p.view_ghost().subtree_set.view().remove(prc_ptr)), ..old_p.view_ghost() }
            } else { old_p.view_ghost() }
            &&& new_p.view_rodata() == old_p.view_rodata()
            &&& new_p.locking_thread() == old_p.locking_thread()
            &&& new_p.being_killed() == old_p.being_killed()
        },
        post.prc_mp.spec_index(parent_ptr).view().children.view() == pre.prc_mp.spec_index(parent_ptr).view().children.view().remove_value(prc_ptr),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) && c != ctn_ptr ==> post.ctn_mp.spec_index(c) == pre.ctn_mp.spec_index(c),
        post.ctn_mp.spec_index(ctn_ptr).view() == pre.ctn_mp.spec_index(ctn_ptr).view(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost {
            owned_prcs: Ghost(pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().remove(prc_ptr)), ..pre.ctn_mp.spec_index(ctn_ptr).view_ghost() }),
        post.ctn_mp.spec_index(ctn_ptr).locking_thread() == pre.ctn_mp.spec_index(ctn_ptr).locking_thread(),
        post.ctn_mp.spec_index(ctn_ptr).control() == pre.ctn_mp.spec_index(ctn_ptr).control(),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_4k_mp.spec_index(a)]
            pre.allc_4k_mp.dom().contains(a) && a != allc_ptr ==> post.allc_4k_mp.spec_index(a).quota.view() == pre.allc_4k_mp.spec_index(a).quota.view(),
        post.pt_mp.dom() == pre.pt_mp.dom().remove(pre.prc_mp.spec_index(prc_ptr).view().pt_ptr),
        forall|t: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(t)] post.pt_mp.dom().contains(t) ==> post.pt_mp.spec_index(t) == pre.pt_mp.spec_index(t) && post.pt_lower.view().spec_index(t) == pre.pt_lower.view().spec_index(t),
        post.it_mp.dom() == match pre.prc_mp.spec_index(prc_ptr).view().it_ptr { Some(it) => pre.it_mp.dom().remove(it), None => pre.it_mp.dom() },
        forall|t: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(t)] post.it_mp.dom().contains(t) ==> post.it_mp.spec_index(t) == pre.it_mp.spec_index(t),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let process = a.prc_mp[prc_ptr];
            let container = a.ctn_mp[ctn_ptr];
            &&& a.prc_mp.dom().contains(prc_ptr)
            &&& process.owning_ctn == ctn_ptr
            &&& a.prc_mp.dom().contains(killer_prc_ptr)
            &&& a.prc_mp[killer_prc_ptr].quota_4k == pre.prc_mp.spec_index(killer_prc_ptr).view().quota_4k
            &&& a.ctn_mp.dom().contains(ctn_ptr)
            &&& container.quota_4k == pre.allc_4k_mp.spec_index(allc_ptr).quota.view().view()
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: a.ctn_mp.insert(ctn_ptr, ContainerU {
                    owned_prcs: container.owned_prcs.remove(prc_ptr), quota_4k: post.allc_4k_mp.spec_index(allc_ptr).quota.view().view(), ..container }),
                prc_mp: Map::new(a.prc_mp.dom().remove(prc_ptr), |p: RwLockProcessPtr| {
                    let q = if p == killer_prc_ptr && a.prc_mp[killer_prc_ptr].owning_ctn == process.owning_ctn {
                        ProcessU { quota_4k: post.prc_mp.spec_index(killer_prc_ptr).view().quota_4k, ..a.prc_mp[p] }
                    } else { a.prc_mp[p] };
                    if process.uppertree_seq.contains(p) {
                        ProcessU { children: if p == parent_ptr { q.children.remove_value(prc_ptr) } else { q.children }, subtree_set: q.subtree_set.remove(prc_ptr), ..q }
                    } else { q }
                }),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, killer_prc_ptr); kernel_container_projection_at(pre, ctn_ptr);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, ctn_ptr);
    kernel_zombie_process_retired_implies_u_container_map(pre, post, prc_ptr, ctn_ptr, allc_ptr);
    kernel_zombie_process_retired_implies_u_process_map(pre, post, killer_prc_ptr, prc_ptr, parent_ptr);
    kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post); kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}
} // verus!
