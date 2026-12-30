// Module group: `kill_retire`, `kill_container`, `kill_container_retire`, `kill_container_pages`, `kill_container_cpus`, `kill_container_walk`, `bindings`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal};

// ---- kill_retire.rs ----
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

// ---- kill_container.rs ----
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

// ---- kill_container_retire.rs ----
verus! {
/// Retiring the container `ctn_ptr` with parent `parent_ptr` drops it with its scheduler, cpu set, offline
/// request table, PCID allocator, and allocators from the projection, drops it from its parent's children and from the
/// subtree of every container in its upper tree, gives its pages to `owner_ptr`, and raises the 4K and 2M quota of
/// `owner_ptr`'s allocators by 5 and 2. Pages are not projected; every process, thread, cpu, and endpoint keeps its state.
pub proof fn kernel_container_retired_implies_u_step(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr)
    requires
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        container_scheduler_wf(pre.ctn_mp, pre.sched_mp),
        container_cpu_set_wf(pre.ctn_mp, pre.cpu_set_mp),
        container_cpu_offline_flags_wf(pre.ctn_mp, pre.cpu_offline_mp),
        container_pcid_allocator_wf(pre.ctn_mp, pre.pcid_allc_mp),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.dom().contains(owner_ptr),
        owner_ptr != ctn_ptr,
        *post == (KernelK { ctn_mp: post.ctn_mp, sched_mp: post.sched_mp, cpu_set_mp: post.cpu_set_mp, pcid_allc_mp: post.pcid_allc_mp,
            pcid_counters_mp: post.pcid_counters_mp, cpu_offline_mp: post.cpu_offline_mp,
            allc_4k_mp: post.allc_4k_mp, allc_2m_mp: post.allc_2m_mp, allc_1g_mp: post.allc_1g_mp, pg_arr: post.pg_arr, ..*pre }),
        post.ctn_mp.dom() == pre.ctn_mp.dom().remove(ctn_ptr),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] post.ctn_mp.dom().contains(c) ==> {
            let old_c = pre.ctn_mp.spec_index(c);
            let new_c = post.ctn_mp.spec_index(c);
            let target = pre.ctn_mp.spec_index(ctn_ptr);
            &&& new_c.view_rodata() == old_c.view_rodata()
            &&& new_c.locking_thread() == old_c.locking_thread()
            &&& new_c.control() == old_c.control()
            &&& new_c.view().zombie == old_c.view().zombie
            &&& new_c.view().root_prc == old_c.view().root_prc
            &&& new_c.view().children.view() == if c == parent_ptr { old_c.view().children.view().remove_value(ctn_ptr) } else { old_c.view().children.view() }
            &&& new_c.view().owned_pgs.view() == if c == owner_ptr { old_c.view().owned_pgs.view().union(target.view().owned_pgs.view()) } else { old_c.view().owned_pgs.view() }
            &&& new_c.view().uppertree_seq == old_c.view().uppertree_seq
            &&& new_c.view_ghost().subtree_set.view() == if target.view().uppertree_seq.view().contains(c) {
                old_c.view_ghost().subtree_set.view().remove(ctn_ptr)
            } else { old_c.view_ghost().subtree_set.view() }
            &&& new_c.view_ghost().owned_prcs == old_c.view_ghost().owned_prcs
            &&& new_c.view_ghost().owned_thrds == old_c.view_ghost().owned_thrds
            &&& new_c.view_ghost().owned_edps == old_c.view_ghost().owned_edps
        },
        post.sched_mp.dom() == pre.sched_mp.dom().remove(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr),
        forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s)] post.sched_mp.dom().contains(s) ==> post.sched_mp.spec_index(s) == pre.sched_mp.spec_index(s),
        post.cpu_set_mp.dom() == pre.cpu_set_mp.dom().remove(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set),
        forall|s: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(s)] post.cpu_set_mp.dom().contains(s) ==> post.cpu_set_mp.spec_index(s) == pre.cpu_set_mp.spec_index(s),
        post.cpu_offline_mp.dom() == pre.cpu_offline_mp.dom().remove(cpu_offline_flags_ptr(ctn_ptr)),
        forall|f: RwLockCpuOfflineFlagsPtr| #![trigger post.cpu_offline_mp.spec_index(f)] post.cpu_offline_mp.dom().contains(f) ==> post.cpu_offline_mp.spec_index(f) == pre.cpu_offline_mp.spec_index(f),
        post.pcid_allc_mp.dom() == pre.pcid_allc_mp.dom().remove(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr),
        forall|a: RwLockPcidAllocatorPtr| #![trigger post.pcid_allc_mp.spec_index(a)] post.pcid_allc_mp.dom().contains(a) ==> post.pcid_allc_mp.spec_index(a) == pre.pcid_allc_mp.spec_index(a),
        post.allc_4k_mp.dom() == pre.allc_4k_mp.dom().remove(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_4k_mp.spec_index(a)]
            post.allc_4k_mp.dom().contains(a) && a != pre.ctn_mp.spec_index(owner_ptr).view_rodata().view().allc_ptr_4k ==> post.allc_4k_mp.spec_index(a).quota.view() == pre.allc_4k_mp.spec_index(a).quota.view(),
        pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(owner_ptr).view_rodata().view().allc_ptr_4k).quota.view().view() + 5
            == post.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(owner_ptr).view_rodata().view().allc_ptr_4k).quota.view().view(),
        post.allc_2m_mp.dom() == pre.allc_2m_mp.dom().remove(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_2m_mp.spec_index(a)]
            post.allc_2m_mp.dom().contains(a) && a != pre.ctn_mp.spec_index(owner_ptr).view_rodata().view().allc_ptr_2m ==> post.allc_2m_mp.spec_index(a).quota.view() == pre.allc_2m_mp.spec_index(a).quota.view(),
        pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(owner_ptr).view_rodata().view().allc_ptr_2m).quota.view().view() + 2
            == post.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(owner_ptr).view_rodata().view().allc_ptr_2m).quota.view().view(),
        post.allc_1g_mp.dom() == pre.allc_1g_mp.dom().remove(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_1g_mp.spec_index(a)] post.allc_1g_mp.dom().contains(a) ==> post.allc_1g_mp.spec_index(a).quota.view() == pre.allc_1g_mp.spec_index(a).quota.view(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let target = a.ctn_mp[ctn_ptr];
            let owner_ro = pre.ctn_mp.spec_index(owner_ptr).view_rodata().view();
            let quota_4k = post.allc_4k_mp.spec_index(owner_ro.allc_ptr_4k).quota.view().view();
            let quota_2m = post.allc_2m_mp.spec_index(owner_ro.allc_ptr_2m).quota.view().view();
            &&& a.ctn_mp.dom().contains(ctn_ptr)
            &&& a.ctn_mp.dom().contains(owner_ptr)
            &&& a.ctn_mp[owner_ptr].quota_4k + 5 == quota_4k
            &&& a.ctn_mp[owner_ptr].quota_2m + 2 == quota_2m
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: Map::new(a.ctn_mp.dom().remove(ctn_ptr), |c: RwLockContainerPtr| {
                    let container = a.ctn_mp[c];
                    ContainerU {
                        children: if c == parent_ptr { container.children.remove_value(ctn_ptr) } else { container.children },
                        subtree_set: if target.uppertree_seq.contains(c) { container.subtree_set.remove(ctn_ptr) } else { container.subtree_set },
                        owned_pgs: if c == owner_ptr { container.owned_pgs.union(target.owned_pgs) } else { container.owned_pgs },
                        quota_4k: if c == owner_ptr { quota_4k } else { container.quota_4k },
                        quota_2m: if c == owner_ptr { quota_2m } else { container.quota_2m },
                        ..container
                    }
                }),
                ..a
            })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let target = a.ctn_mp[ctn_ptr];
    let owner_ro = pre.ctn_mp.spec_index(owner_ptr).view_rodata().view();
    let quota_4k = post.allc_4k_mp.spec_index(owner_ro.allc_ptr_4k).quota.view().view();
    let quota_2m = post.allc_2m_mp.spec_index(owner_ro.allc_ptr_2m).quota.view().view();
    kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(pre, owner_ptr);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, ctn_ptr); container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, ctn_ptr);
    container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, ctn_ptr); container_cpu_offline_flags_wf_container_at(pre.ctn_mp, pre.cpu_offline_mp, ctn_ptr);
    container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, ctn_ptr); container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, owner_ptr);
    assert_maps_equal!(b.ctn_mp, Map::new(a.ctn_mp.dom().remove(ctn_ptr), |c: RwLockContainerPtr| {
        let container = a.ctn_mp[c];
        ContainerU {
            children: if c == parent_ptr { container.children.remove_value(ctn_ptr) } else { container.children },
            subtree_set: if target.uppertree_seq.contains(c) { container.subtree_set.remove(ctn_ptr) } else { container.subtree_set },
            owned_pgs: if c == owner_ptr { container.owned_pgs.union(target.owned_pgs) } else { container.owned_pgs },
            quota_4k: if c == owner_ptr { quota_4k } else { container.quota_4k },
            quota_2m: if c == owner_ptr { quota_2m } else { container.quota_2m },
            ..container
        }
    }), c => {
        if post.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c);
            container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c); container_scheduler_wf_container_at(pre.ctn_mp, pre.sched_mp, c);
            container_cpu_set_wf_container_at(pre.ctn_mp, pre.cpu_set_mp, c); container_cpu_offline_flags_wf_container_at(pre.ctn_mp, pre.cpu_offline_mp, c);
            container_pcid_allocator_wf_container_at(pre.ctn_mp, pre.pcid_allc_mp, c);
        }
    });
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post);
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}
}

// ---- kill_container_pages.rs ----
verus! {
/// Moving a free 4K page, which spans the pages `moved` of the container `src`, from `src` to the container `dst`
/// while one page of 4K quota moves from the 4K allocator of `src` to that of `dst` changes only those two containers'
/// pages and 4K quota in the projection. Pages and allocators are not projected.
pub proof fn kernel_container_free_4k_page_moved_implies_u_step(pre: &KernelK, post: &KernelK, src: RwLockContainerPtr, dst: RwLockContainerPtr, moved: Set<PagePtr>)
    requires
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        src != dst,
        pre.ctn_mp.dom().contains(src),
        pre.ctn_mp.dom().contains(dst),
        *post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, allc_4k_mp: post.allc_4k_mp, ..*pre }),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) && c != src && c != dst ==> post.ctn_mp.spec_index(c) == pre.ctn_mp.spec_index(c),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
            c == src || c == dst ==> {
                &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
                &&& post.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
                &&& post.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
                &&& post.ctn_mp.spec_index(c).control() == pre.ctn_mp.spec_index(c).control()
                &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..pre.ctn_mp.spec_index(c).view() })
            },
        moved.subset_of(pre.ctn_mp.spec_index(src).view().owned_pgs.view()),
        post.ctn_mp.spec_index(src).view().owned_pgs.view() == pre.ctn_mp.spec_index(src).view().owned_pgs.view().difference(moved),
        post.ctn_mp.spec_index(dst).view().owned_pgs.view() == pre.ctn_mp.spec_index(dst).view().owned_pgs.view().union(moved),
        post.allc_4k_mp.dom() == pre.allc_4k_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_4k_mp.spec_index(a)]
            pre.allc_4k_mp.dom().contains(a) && a != pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_4k && a != pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_4k
                ==> post.allc_4k_mp.spec_index(a) == pre.allc_4k_mp.spec_index(a),
        0 < pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_4k).quota.view().value,
        post.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_4k).quota.view().value
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_4k).quota.view().value - 1,
        post.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_4k).quota.view().value
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_4k).quota.view().value + 1,
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let target = a.ctn_mp[src];
            let owner = a.ctn_mp[dst];
            &&& a.ctn_mp.dom().contains(src)
            &&& a.ctn_mp.dom().contains(dst)
            &&& 0 < target.quota_4k
            &&& moved.subset_of(target.owned_pgs)
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: a.ctn_mp.insert(src, ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_4k: (target.quota_4k - 1) as usize, ..target })
                    .insert(dst, ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_4k: (owner.quota_4k + 1) as usize, ..owner }),
                ..a
            })
        }),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let target = a.ctn_mp[src];
    let owner = a.ctn_mp[dst];
    let x = ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_4k: (target.quota_4k - 1) as usize, ..target };
    let y = ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_4k: (owner.quota_4k + 1) as usize, ..owner };
    let expected = a.ctn_mp.insert(src, x).insert(dst, y);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, src); container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, dst);
    kernel_container_projection_at(pre, src); kernel_container_projection_at(pre, dst);
    assert(b.ctn_mp[src] == x) by { kernel_container_projection_at(post, src); };
    assert(b.ctn_mp[dst] == y) by { kernel_container_projection_at(post, dst); };
    assert_maps_equal!(b.ctn_mp, expected, c => {
        if pre.ctn_mp.dom().contains(c) && c != src && c != dst {
            kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c);
        }
    });
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post);
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Moving a free 2M page, which spans the pages `moved` of the container `src`, from `src` to the container `dst`
/// while one page of 2M quota moves from the 2M allocator of `src` to that of `dst` changes only those two containers'
/// pages and 2M quota in the projection. Pages and allocators are not projected.
pub proof fn kernel_container_free_2m_page_moved_implies_u_step(pre: &KernelK, post: &KernelK, src: RwLockContainerPtr, dst: RwLockContainerPtr, moved: Set<PagePtr>)
    requires
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        src != dst,
        pre.ctn_mp.dom().contains(src),
        pre.ctn_mp.dom().contains(dst),
        *post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, allc_2m_mp: post.allc_2m_mp, ..*pre }),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) && c != src && c != dst ==> post.ctn_mp.spec_index(c) == pre.ctn_mp.spec_index(c),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
            c == src || c == dst ==> {
                &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
                &&& post.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
                &&& post.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
                &&& post.ctn_mp.spec_index(c).control() == pre.ctn_mp.spec_index(c).control()
                &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..pre.ctn_mp.spec_index(c).view() })
            },
        moved.subset_of(pre.ctn_mp.spec_index(src).view().owned_pgs.view()),
        post.ctn_mp.spec_index(src).view().owned_pgs.view() == pre.ctn_mp.spec_index(src).view().owned_pgs.view().difference(moved),
        post.ctn_mp.spec_index(dst).view().owned_pgs.view() == pre.ctn_mp.spec_index(dst).view().owned_pgs.view().union(moved),
        post.allc_2m_mp.dom() == pre.allc_2m_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_2m_mp.spec_index(a)]
            pre.allc_2m_mp.dom().contains(a) && a != pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_2m && a != pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_2m
                ==> post.allc_2m_mp.spec_index(a) == pre.allc_2m_mp.spec_index(a),
        0 < pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_2m).quota.view().value,
        post.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_2m).quota.view().value
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_2m).quota.view().value - 1,
        post.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_2m).quota.view().value
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_2m).quota.view().value + 1,
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let target = a.ctn_mp[src];
            let owner = a.ctn_mp[dst];
            &&& a.ctn_mp.dom().contains(src)
            &&& a.ctn_mp.dom().contains(dst)
            &&& 0 < target.quota_2m
            &&& moved.subset_of(target.owned_pgs)
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: a.ctn_mp.insert(src, ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_2m: (target.quota_2m - 1) as usize, ..target })
                    .insert(dst, ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_2m: (owner.quota_2m + 1) as usize, ..owner }),
                ..a
            })
        }),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let target = a.ctn_mp[src];
    let owner = a.ctn_mp[dst];
    let x = ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_2m: (target.quota_2m - 1) as usize, ..target };
    let y = ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_2m: (owner.quota_2m + 1) as usize, ..owner };
    let expected = a.ctn_mp.insert(src, x).insert(dst, y);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, src); container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, dst);
    kernel_container_projection_at(pre, src); kernel_container_projection_at(pre, dst);
    assert(b.ctn_mp[src] == x) by { kernel_container_projection_at(post, src); };
    assert(b.ctn_mp[dst] == y) by { kernel_container_projection_at(post, dst); };
    assert_maps_equal!(b.ctn_mp, expected, c => {
        if pre.ctn_mp.dom().contains(c) && c != src && c != dst {
            kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c);
        }
    });
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post);
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// Moving a free 1G page, which spans the pages `moved` of the container `src`, from `src` to the container `dst` while one page of 1G quota moves from the 1G allocator of `src` to that of `dst` changes only those two containers' pages and 1G quota in the projection. Pages and allocators
/// are not projected.
pub proof fn kernel_container_free_1g_page_moved_implies_u_step(pre: &KernelK, post: &KernelK, src: RwLockContainerPtr, dst: RwLockContainerPtr, moved: Set<PagePtr>)
    requires
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        src != dst,
        pre.ctn_mp.dom().contains(src),
        pre.ctn_mp.dom().contains(dst),
        *post == (KernelK { pg_arr: post.pg_arr, ctn_mp: post.ctn_mp, allc_1g_mp: post.allc_1g_mp, ..*pre }),
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)] pre.ctn_mp.dom().contains(c) && c != src && c != dst ==> post.ctn_mp.spec_index(c) == pre.ctn_mp.spec_index(c),
        forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
            c == src || c == dst ==> {
                &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
                &&& post.ctn_mp.spec_index(c).view_ghost() == pre.ctn_mp.spec_index(c).view_ghost()
                &&& post.ctn_mp.spec_index(c).locking_thread() == pre.ctn_mp.spec_index(c).locking_thread()
                &&& post.ctn_mp.spec_index(c).control() == pre.ctn_mp.spec_index(c).control()
                &&& post.ctn_mp.spec_index(c).view() == (Container { owned_pgs: post.ctn_mp.spec_index(c).view().owned_pgs, ..pre.ctn_mp.spec_index(c).view() })
            },
        moved.subset_of(pre.ctn_mp.spec_index(src).view().owned_pgs.view()),
        post.ctn_mp.spec_index(src).view().owned_pgs.view() == pre.ctn_mp.spec_index(src).view().owned_pgs.view().difference(moved),
        post.ctn_mp.spec_index(dst).view().owned_pgs.view() == pre.ctn_mp.spec_index(dst).view().owned_pgs.view().union(moved),
        post.allc_1g_mp.dom() == pre.allc_1g_mp.dom(),
        forall|a: RwLockPageAllocatorPtr| #![trigger post.allc_1g_mp.spec_index(a)]
            pre.allc_1g_mp.dom().contains(a) && a != pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_1g && a != pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_1g
                ==> post.allc_1g_mp.spec_index(a) == pre.allc_1g_mp.spec_index(a),
        0 < pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_1g).quota.view().value,
        post.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_1g).quota.view().value
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(src).view_rodata().view().allc_ptr_1g).quota.view().value - 1,
        post.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_1g).quota.view().value
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(dst).view_rodata().view().allc_ptr_1g).quota.view().value + 1,
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let target = a.ctn_mp[src];
            let owner = a.ctn_mp[dst];
            &&& a.ctn_mp.dom().contains(src)
            &&& a.ctn_mp.dom().contains(dst)
            &&& 0 < target.quota_1g
            &&& moved.subset_of(target.owned_pgs)
            &&& kernel_k_to_kernel_u(*post) == (KernelU {
                ctn_mp: a.ctn_mp.insert(src, ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_1g: (target.quota_1g - 1) as usize, ..target })
                    .insert(dst, ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_1g: (owner.quota_1g + 1) as usize, ..owner }),
                ..a
            })
        }),
        kernel_k_to_kernel_u(*pre) != kernel_k_to_kernel_u(*post),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    kernel_cpu_tlbs_needflush_and_current_pcids_unchanged_implies_u_cpu_tlb_eq(pre, post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let target = a.ctn_mp[src];
    let owner = a.ctn_mp[dst];
    let x = ContainerU { owned_pgs: target.owned_pgs.difference(moved), quota_1g: (target.quota_1g - 1) as usize, ..target };
    let y = ContainerU { owned_pgs: owner.owned_pgs.union(moved), quota_1g: (owner.quota_1g + 1) as usize, ..owner };
    let expected = a.ctn_mp.insert(src, x).insert(dst, y);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, src); container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, dst);
    kernel_container_projection_at(pre, src); kernel_container_projection_at(pre, dst);
    assert(b.ctn_mp[src] == x) by { kernel_container_projection_at(post, src); };
    assert(b.ctn_mp[dst] == y) by { kernel_container_projection_at(post, dst); };
    assert_maps_equal!(b.ctn_mp, expected, c => {
        if pre.ctn_mp.dom().contains(c) && c != src && c != dst {
            kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c);
        }
    });
    kernel_process_maps_unchanged_implies_u_process_map(pre, post); kernel_cpu_array_unchanged_implies_u_cpu_array(pre, post);
    kernel_thread_map_unchanged_implies_u_thread_map(pre, post); kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre, post);
}

/// A container whose 4K and 2M allocators hold no quota, whose 1G allocator holds exactly its free pages as quota, and whose 1G global pool is empty has no quota of any size in the projection; no 1G cpu cache holds a page.
pub proof fn container_allocators_hold_no_quota_implies_projected_container_quotas_zero(krnl: &KernelK, ctn_ptr: RwLockContainerPtr)
    requires
        krnl.inv(),
        krnl.ctn_mp.dom().contains(ctn_ptr),
        krnl.allc_4k_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k).quota.view().value == 0,
        krnl.allc_2m_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_2m).quota.view().value == 0,
        krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g).quota.view().value
            == krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g).total_free_pgs.view(),
        krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g).global_pool.view().view().len() == 0,
    ensures
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom().contains(ctn_ptr),
        kernel_k_to_kernel_u(*krnl).ctn_mp[ctn_ptr].quota_4k == 0,
        kernel_k_to_kernel_u(*krnl).ctn_mp[ctn_ptr].quota_2m == 0,
        kernel_k_to_kernel_u(*krnl).ctn_mp[ctn_ptr].quota_1g == 0,
        ({
            let allocator = krnl.allc_1g_mp.spec_index(krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g);
            &&& allocator.quota.view().value == 0
            &&& forall|i: CpuId| #![trigger allocator.cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i) ==> allocator.cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0
        }),
{
    let allc_ptr = krnl.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_1g;
    let allocator = krnl.allc_1g_mp.spec_index(allc_ptr);
    kernel_container_projection_at(krnl, ctn_ptr); container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
    allocator_objects_wf_implies_map_perms_wf(krnl.allc_1g_mp); allocator_objects_wf_at(krnl.allc_1g_mp, allc_ptr); allocator.global_pool.view().linked_list.wf_implies_view_len_eq_len();
    assert(forall|i: CpuId| #![trigger allocator.cpu_caches.spec_index(i)] index_valid(NUM_CPUS, i) ==> allocator.cpu_caches.spec_index(i).view().view().linked_list.view().len() == 0) by {
        reveal(allocator_1g_cpu_caches_empty_wf);
    };
    allocator.cpu_caches.view_index_eq_element_value(); empty_caches_implies_cache_len_fold_zero(allocator.cpu_caches.view());
}
} // verus!

// ---- kill_container_cpus.rs ----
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

// ---- kill_container_walk.rs ----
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

// ---- bindings.rs ----
verus! {
/// Every cpu slot of the user projection, without unfolding the other projected maps.
pub proof fn kernel_k_to_kernel_u_implies_cpu_array_from_cpu_arr(krnl: &KernelK)
    ensures
        kernel_k_to_kernel_u(*krnl).cpu_arr.len() == NUM_CPUS,
        forall|c: CpuId| #![trigger kernel_k_to_kernel_u(*krnl).cpu_arr[c as int]] index_valid(NUM_CPUS, c) ==> kernel_k_to_kernel_u(*krnl).cpu_arr[c as int] == (CpuU {
            lock_state: krnl.cpu_arr.spec_index(c).value.lock_state_u(), owning_ctn: krnl.cpu_arr.spec_index(c).value.view().view().owning_ctn,
            state: krnl.cpu_arr.spec_index(c).value.view().view().state, current_prc: krnl.cpu_arr.spec_index(c).value.view().view().current_prc,
            current_thrd: krnl.cpu_arr.spec_index(c).value.view().view().current_thrd, being_killed: krnl.cpu_arr.spec_index(c).value.being_killed(),
            op: krnl.cpu_op.view().view()[c as int],
        }),
{ reveal(kernel_k_to_kernel_u); }

/// The stored U snapshot is the projection of every state that keeps the snapshot's non-lock fields and observable lock
/// modes.
pub proof fn kernel_snapshot_nonlock_fields_and_lock_states_unchanged_implies_u_eq(tracked steps: &KernelSteps, krnl: &KernelK)
    requires
        process_objects_wf(krnl.prc_mp),
        process_pagetable_wf(krnl.prc_mp, krnl.pt_mp),
        process_iommu_table_wf(krnl.prc_mp, krnl.it_mp),
        kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), krnl),
        kernel_endpoint_nonlock_fields_unchanged(steps.snapshot_k().edp_mp, krnl.edp_mp),
        krnl.irt.view().owners() == steps.snapshot_k().irt.view().owners(),
        krnl.irt.view().iommu_roots() == steps.snapshot_k().irt.view().iommu_roots(),
        krnl.cpu_tlb.view() == steps.snapshot_k().cpu_tlb.view(),
        krnl.cpu_op.view().view() == steps.snapshot_k().cpu_op.view().view(),
        krnl.iommu_tlb.view() == steps.snapshot_k().iommu_tlb.view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), krnl),
        forall|p: RwLockContainerPtr| #![trigger krnl.ctn_mp.spec_index(p)]
            krnl.ctn_mp.dom().contains(p) && steps.snapshot_k().ctn_mp.dom().contains(p) ==> {
                &&& krnl.ctn_mp.spec_index(p).lock_state_u() == steps.snapshot_k().ctn_mp.spec_index(p).lock_state_u()
                &&& krnl.ctn_mp.spec_index(p).write_owner_u() == steps.snapshot_k().ctn_mp.spec_index(p).write_owner_u()
            },
        forall|p: RwLockProcessPtr| #![trigger krnl.prc_mp.spec_index(p)]
            krnl.prc_mp.dom().contains(p) && steps.snapshot_k().prc_mp.dom().contains(p) ==> krnl.prc_mp.spec_index(p).lock_state_u() == steps.snapshot_k().prc_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockPageTableRoot| #![trigger krnl.pt_mp.spec_index(p)]
            krnl.pt_mp.dom().contains(p) && steps.snapshot_k().pt_mp.dom().contains(p) ==> {
                &&& krnl.pt_mp.spec_index(p).lock_state_u() == steps.snapshot_k().pt_mp.spec_index(p).lock_state_u()
                &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(steps.snapshot_k().pt_mp, steps.snapshot_k().pt_lower.view(), p).lower.pt_window_locks
            },
        forall|p: RwLockPageTableRoot| #![trigger krnl.it_mp.spec_index(p)]
            krnl.it_mp.dom().contains(p) && steps.snapshot_k().it_mp.dom().contains(p) ==> krnl.it_mp.spec_index(p).lock_state_u() == steps.snapshot_k().it_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockThreadPtr| #![trigger krnl.thrd_mp.spec_index(p)]
            krnl.thrd_mp.dom().contains(p) && steps.snapshot_k().thrd_mp.dom().contains(p) ==> krnl.thrd_mp.spec_index(p).lock_state_u() == steps.snapshot_k().thrd_mp.spec_index(p).lock_state_u(),
        forall|p: RwLockEndpointPtr| #![trigger krnl.edp_mp.spec_index(p)]
            krnl.edp_mp.dom().contains(p) && steps.snapshot_k().edp_mp.dom().contains(p) ==> krnl.edp_mp.spec_index(p).lock_state_u() == steps.snapshot_k().edp_mp.spec_index(p).lock_state_u(),
        forall|i: CpuId| #![trigger krnl.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> krnl.cpu_arr.spec_index(i).value.lock_state_u() == steps.snapshot_k().cpu_arr.spec_index(i).value.lock_state_u(),
    ensures
        steps.snapshot_u() == kernel_k_to_kernel_u(*krnl),
{
    use_type_invariant(steps);
    kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(&steps.snapshot_k(), krnl);
}
}
