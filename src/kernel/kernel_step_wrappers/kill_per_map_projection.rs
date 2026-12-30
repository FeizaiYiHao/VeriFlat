// Module group: `kill_per_map_projection`, `owner_and_tables_per_map_projection`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_sets_equal};
use crate::*;

// ---- kill_per_map_projection.rs ----
verus! {
/// An unchanged cpu array and running state project to an unchanged cpu array.
pub proof fn kernel_cpu_array_unchanged_implies_u_cpu_array(pre: &KernelK, post: &KernelK)
    requires
        post.cpu_arr == pre.cpu_arr,
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
    ensures kernel_k_to_kernel_u(*post).cpu_arr == kernel_k_to_kernel_u(*pre).cpu_arr,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert_seqs_equal!(kernel_k_to_kernel_u(*post).cpu_arr == kernel_k_to_kernel_u(*pre).cpu_arr, i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(pre, i as usize); kernel_cpu_projection_at(post, i as usize); }
    });
}

/// Unchanged containers, cpu sets, offline flags, schedulers, PCID allocators, and page allocators project to an unchanged
/// container map.
pub proof fn kernel_container_maps_unchanged_implies_u_container_map(pre: &KernelK, post: &KernelK)
    requires
        post.ctn_mp == pre.ctn_mp,
        post.cpu_set_mp == pre.cpu_set_mp,
        post.cpu_offline_mp == pre.cpu_offline_mp,
        post.sched_mp == pre.sched_mp,
        post.pcid_allc_mp == pre.pcid_allc_mp,
        post.allc_4k_mp == pre.allc_4k_mp,
        post.allc_2m_mp == pre.allc_2m_mp,
        post.allc_1g_mp == pre.allc_1g_mp,
    ensures kernel_k_to_kernel_u(*post).ctn_mp == kernel_k_to_kernel_u(*pre).ctn_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).ctn_mp, kernel_k_to_kernel_u(*pre).ctn_mp, c => {
        if pre.ctn_mp.dom().contains(c) { kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c); }
    });
}

/// Unchanged processes and tables project to an unchanged process map.
pub proof fn kernel_process_maps_unchanged_implies_u_process_map(pre: &KernelK, post: &KernelK)
    requires
        post.prc_mp == pre.prc_mp,
        post.pt_mp == pre.pt_mp,
        post.pt_lower == pre.pt_lower,
        post.it_mp == pre.it_mp,
    ensures kernel_k_to_kernel_u(*post).prc_mp == kernel_k_to_kernel_u(*pre).prc_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).prc_mp, kernel_k_to_kernel_u(*pre).prc_mp, p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p); }
    });
}

/// An unchanged thread map projects to an unchanged thread map.
pub proof fn kernel_thread_map_unchanged_implies_u_thread_map(pre: &KernelK, post: &KernelK)
    requires
        post.thrd_mp == pre.thrd_mp,
        post.cpu_regs.view().view() == pre.cpu_regs.view().view(),
        post.cpu_fp.view().view() == pre.cpu_fp.view().view(),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
    ensures kernel_k_to_kernel_u(*post).thrd_mp == kernel_k_to_kernel_u(*pre).thrd_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).thrd_mp, kernel_k_to_kernel_u(*pre).thrd_mp, t => {
        if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); kernel_thread_projection_at(post, t); }
    });
}

/// An unchanged endpoint map projects to an unchanged endpoint map.
pub proof fn kernel_endpoint_map_unchanged_implies_u_endpoint_map(pre: &KernelK, post: &KernelK)
    requires post.edp_mp == pre.edp_mp,
    ensures kernel_k_to_kernel_u(*post).edp_mp == kernel_k_to_kernel_u(*pre).edp_mp,
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    assert_maps_equal!(kernel_k_to_kernel_u(*post).edp_mp, kernel_k_to_kernel_u(*pre).edp_mp, e => {
        if pre.edp_mp.dom().contains(e) { kernel_endpoint_projection_at(pre, e); kernel_endpoint_projection_at(post, e); }
    });
}

/// Retiring the zombie process `prc_ptr` drops it from the processes of its container `ctn_ptr` and sets that
/// container's 4K quota to the new quota of its 4K allocator `allc_ptr` in the container projection.
pub proof fn kernel_zombie_process_retired_implies_u_container_map(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, allc_ptr: RwLockPageAllocatorPtr,
)
    requires
        container_allocator_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().allc_ptr_4k == allc_ptr,
        *post == (KernelK { prc_mp: post.prc_mp, ctn_mp: post.ctn_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, it_mp: post.it_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..*pre }),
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
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let container = a.ctn_mp[ctn_ptr];
            kernel_k_to_kernel_u(*post).ctn_mp == a.ctn_mp.insert(ctn_ptr, ContainerU {
                owned_prcs: container.owned_prcs.remove(prc_ptr), quota_4k: post.allc_4k_mp.spec_index(allc_ptr).quota.view().view(), ..container })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let quota = post.allc_4k_mp.spec_index(allc_ptr).quota.view().view();
    kernel_container_projection_at(pre, ctn_ptr); kernel_container_projection_at(post, ctn_ptr);
    container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, ctn_ptr);
    let container = a.ctn_mp[ctn_ptr];
    assert_maps_equal!(b.ctn_mp, a.ctn_mp.insert(ctn_ptr, ContainerU { owned_prcs: container.owned_prcs.remove(prc_ptr), quota_4k: quota, ..container }), c => {
        if pre.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c);
            container_allocator_wf_at(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp, c);
        }
    });
}

/// Retiring the zombie process `prc_ptr`, whose parent is `parent_ptr`, drops it from the process projection, from its
/// parent's children, and from its ancestors' subtrees; every remaining process keeps its tables.
pub proof fn kernel_zombie_process_retired_implies_u_process_map(pre: &KernelK, post: &KernelK, killer_prc_ptr: RwLockProcessPtr, prc_ptr: RwLockProcessPtr, parent_ptr: RwLockProcessPtr)
    requires
        process_objects_wf(pre.prc_mp),
        pre.prc_mp.dom().contains(killer_prc_ptr),
        killer_prc_ptr != prc_ptr,
        process_pagetable_wf(pre.prc_mp, pre.pt_mp),
        process_iommu_table_wf(pre.prc_mp, pre.it_mp),
        pre.prc_mp.dom().contains(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().parent == Some(parent_ptr),
        pre.prc_mp.spec_index(prc_ptr).view().uppertree_seq.view().contains(parent_ptr),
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
        post.pt_mp.dom() == pre.pt_mp.dom().remove(pre.prc_mp.spec_index(prc_ptr).view().pt_ptr),
        forall|t: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(t)] post.pt_mp.dom().contains(t) ==> post.pt_mp.spec_index(t) == pre.pt_mp.spec_index(t) && post.pt_lower.view().spec_index(t) == pre.pt_lower.view().spec_index(t),
        post.it_mp.dom() == match pre.prc_mp.spec_index(prc_ptr).view().it_ptr { Some(it) => pre.it_mp.dom().remove(it), None => pre.it_mp.dom() },
        forall|t: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(t)] post.it_mp.dom().contains(t) ==> post.it_mp.spec_index(t) == pre.it_mp.spec_index(t),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let process = a.prc_mp[prc_ptr];
            kernel_k_to_kernel_u(*post).prc_mp == Map::new(a.prc_mp.dom().remove(prc_ptr), |p: RwLockProcessPtr| {
                let q = if p == killer_prc_ptr && a.prc_mp[killer_prc_ptr].owning_ctn == process.owning_ctn {
                    ProcessU { quota_4k: post.prc_mp.spec_index(killer_prc_ptr).view().quota_4k, ..a.prc_mp[p] }
                } else { a.prc_mp[p] };
                if process.uppertree_seq.contains(p) {
                    ProcessU { children: if p == parent_ptr { q.children.remove_value(prc_ptr) } else { q.children }, subtree_set: q.subtree_set.remove(prc_ptr), ..q }
                } else { q }
            })
        }),
{
    hide(Map::filter_keys);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    kernel_process_projection_at(pre, prc_ptr); kernel_process_projection_at(pre, killer_prc_ptr);
    let process = a.prc_mp[prc_ptr];
    let retired = Map::new(a.prc_mp.dom().remove(prc_ptr), |p: RwLockProcessPtr| {
        let q = if p == killer_prc_ptr && a.prc_mp[killer_prc_ptr].owning_ctn == process.owning_ctn {
            ProcessU { quota_4k: post.prc_mp.spec_index(killer_prc_ptr).view().quota_4k, ..a.prc_mp[p] }
        } else { a.prc_mp[p] };
        if process.uppertree_seq.contains(p) {
            ProcessU { children: if p == parent_ptr { q.children.remove_value(prc_ptr) } else { q.children }, subtree_set: q.subtree_set.remove(prc_ptr), ..q }
        } else { q }
    });
    assert_maps_equal!(b.prc_mp, retired, p => {
        if post.prc_mp.dom().contains(p) {
            kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p);
            let old_p = pre.prc_mp.spec_index(p).view();
            if !old_p.zombie {
                process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, p); process_pagetable_wf_process_at(pre.prc_mp, pre.pt_mp, prc_ptr);
                if old_p.it_ptr is Some {
                    process_iommu_table_wf_process_at(pre.prc_mp, pre.it_mp, p); process_iommu_table_wf_process_at(pre.prc_mp, pre.it_mp, prc_ptr);
                }
            }
        }
    });
}

/// The PCID allocator `allc_ptr` releasing the PCID of the process `prc_ptr` adds that PCID to its container's
/// free PCIDs in the container projection.
pub proof fn kernel_process_zombified_implies_u_container_map(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, allc_ptr: RwLockPcidAllocatorPtr)
    requires
        pre.inv(),
        !pre.prc_mp.spec_index(prc_ptr).view().zombie,
        pre.prc_mp.dom().contains(prc_ptr),
        pre.ctn_mp.dom().contains(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn),
        container_pcid_allocator_wf(pre.ctn_mp, pre.pcid_allc_mp),
        pre.ctn_mp.spec_index(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn).view_rodata().view().pcid_allc_ptr == allc_ptr,
        pre.pcid_allc_mp.dom().contains(allc_ptr),
        pcid_valid(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid != KERNEL_DEFAULT_PCID,
        *post == (KernelK { prc_mp: post.prc_mp, pcid_allc_mp: post.pcid_allc_mp, pcid_counters_mp: post.pcid_counters_mp, ..*pre }),
        post.pcid_allc_mp.unchanged_except(&pre.pcid_allc_mp, allc_ptr),
        post.pcid_allc_mp.spec_index(allc_ptr).view().free_stack.view() == {
            let free = pre.pcid_allc_mp.spec_index(allc_ptr).view().free_stack.view();
            if pre.pcid_counters_mp.spec_index(pcid_counters_ptr(allc_ptr)).cells.spec_index(pre.prc_mp.spec_index(prc_ptr).view().pcid).view().view().count == 1 {
                free.push(pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pcid)
            } else { free }
        },
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let process = a.prc_mp[prc_ptr];
            let container = a.ctn_mp[process.owning_ctn];
            kernel_k_to_kernel_u(*post).ctn_mp == a.ctn_mp.insert(process.owning_ctn, ContainerU { free_pcids: if process_sole_live_pcid_holder(a, prc_ptr) { container.free_pcids.push(process.pcid) } else { container.free_pcids }, ..container })
        }),
{
    process_pcid_counter_wf_implies_sole_live_holder_count(pre, prc_ptr);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let ctn_ptr = pre.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn;
    kernel_process_projection_at(pre, prc_ptr);
    kernel_container_projection_at(pre, ctn_ptr);
    let process = a.prc_mp[prc_ptr];
    let container = a.ctn_mp[ctn_ptr];
    assert_maps_equal!(b.ctn_mp, a.ctn_mp.insert(ctn_ptr, ContainerU { free_pcids: if process_sole_live_pcid_holder(a, prc_ptr) { container.free_pcids.push(process.pcid) } else { container.free_pcids }, ..container }), c => {
        if pre.ctn_mp.dom().contains(c) {
            kernel_container_projection_at(pre, c); kernel_container_projection_at(post, c);
            if c != ctn_ptr {
                let a = pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr;
                assert(pre.pcid_allc_mp.dom().contains(a) && a != allc_ptr) by { reveal(container_pcid_allocator_wf); };
            }
        }
    });
}

/// Making the live process `prc_ptr` a zombie hides its tables in the process projection.
pub proof fn kernel_process_zombified_implies_u_process_map(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr)
    requires
        pre.prc_mp.dom().contains(prc_ptr),
        *post == (KernelK { prc_mp: post.prc_mp, pcid_allc_mp: post.pcid_allc_mp, pcid_counters_mp: post.pcid_counters_mp, ..*pre }),
        post.prc_mp.dom() == pre.prc_mp.dom(),
        forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)] pre.prc_mp.dom().contains(p) && p != prc_ptr ==> post.prc_mp.spec_index(p) == pre.prc_mp.spec_index(p),
        post.prc_mp.spec_index(prc_ptr).view() == (Process { zombie: true, state: post.prc_mp.spec_index(prc_ptr).view().state, ..pre.prc_mp.spec_index(prc_ptr).view() }),
        post.prc_mp.spec_index(prc_ptr).view_rodata() == pre.prc_mp.spec_index(prc_ptr).view_rodata(),
        post.prc_mp.spec_index(prc_ptr).view_ghost() == pre.prc_mp.spec_index(prc_ptr).view_ghost(),
        post.prc_mp.spec_index(prc_ptr).locking_thread() == pre.prc_mp.spec_index(prc_ptr).locking_thread(),
        post.prc_mp.spec_index(prc_ptr).being_killed() == pre.prc_mp.spec_index(prc_ptr).being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).prc_mp == a.prc_mp.insert(prc_ptr, ProcessU { zombie: true, pt: None, it: None, ..a.prc_mp[prc_ptr] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    kernel_process_projection_at(pre, prc_ptr);
    let process = a.prc_mp[prc_ptr];
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(prc_ptr, ProcessU { zombie: true, pt: None, it: None, ..process }), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); kernel_process_projection_at(post, p); }
    });
}
} // verus!

// ---- owner_and_tables_per_map_projection.rs ----
verus! {
/// Cpu `cpu` unlocked and moved to container `target`, every other cpu unchanged, projects to that cpu-array update.
pub proof fn kernel_cpu_owner_changed_implies_u_cpu_array(before: &KernelK, after: &KernelK, cpu: CpuId, target: RwLockContainerPtr)
    requires
        index_valid(NUM_CPUS, cpu),
        after.cpu_arr.entries_unchanged_except(&before.cpu_arr, cpu),
        after.cpu_op.view().view() == before.cpu_op.view().view(),
        after.cpu_arr.spec_index(cpu).value.view().view().owning_ctn == target,
        after.cpu_arr.spec_index(cpu).value.view().view().state == before.cpu_arr.spec_index(cpu).value.view().view().state,
        after.cpu_arr.spec_index(cpu).value.view().view().current_prc == before.cpu_arr.spec_index(cpu).value.view().view().current_prc,
        after.cpu_arr.spec_index(cpu).value.view().view().current_thrd == before.cpu_arr.spec_index(cpu).value.view().view().current_thrd,
        after.cpu_arr.spec_index(cpu).value.locking_thread() is None,
        after.cpu_arr.spec_index(cpu).value.being_killed() == before.cpu_arr.spec_index(cpu).value.being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).cpu_arr == a.cpu_arr.update(cpu as int, CpuU { lock_state: LockStateU::Unlocked, owning_ctn: target, ..a.cpu_arr[cpu as int] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let a = kernel_k_to_kernel_u(*before);
    let b = kernel_k_to_kernel_u(*after);
    assert_seqs_equal!(b.cpu_arr == a.cpu_arr.update(cpu as int, CpuU { lock_state: LockStateU::Unlocked, owning_ctn: target, ..a.cpu_arr[cpu as int] }), i => {
        if 0 <= i < NUM_CPUS { kernel_cpu_projection_at(before, i as usize); kernel_cpu_projection_at(after, i as usize); }
    });
}

/// Page `page` moved from container `source` to container `target` with both cpu sets unlocked, every other container field,
/// scheduler shard, and cpu-set lock owner unchanged, projects to that container-map update.
pub proof fn kernel_page_owner_changed_implies_u_container_map(before: &KernelK, after: &KernelK, source: RwLockContainerPtr, target: RwLockContainerPtr, page: PagePtr)
    requires
        container_scheduler_wf(before.ctn_mp, before.sched_mp),
        container_cpu_set_wf(before.ctn_mp, before.cpu_set_mp),
        *after == (KernelK { pg_arr: after.pg_arr, ctn_mp: after.ctn_mp, cpu_arr: after.cpu_arr, cpu_set_mp: after.cpu_set_mp, sched_mp: after.sched_mp, ..*before }),
        forall|s: RwLockSchedulerPtr| #![trigger after.sched_mp.spec_index(s)] before.sched_mp.dom().contains(s) ==>
            scheduler_shards_of(after.sched_mp.spec_index(s)) == scheduler_shards_of(before.sched_mp.spec_index(s)),
        source != target,
        before.ctn_mp.dom().contains(source),
        before.ctn_mp.dom().contains(target),
        after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(source).view_rodata().view().cpu_set).locking_thread() is None,
        after.cpu_set_mp.spec_index(before.ctn_mp.spec_index(target).view_rodata().view().cpu_set).locking_thread() is None,
        forall|p: RwLockCpuSetPtr| #![trigger after.cpu_set_mp.spec_index(p)] before.cpu_set_mp.dom().contains(p) && p != before.ctn_mp.spec_index(source).view_rodata().view().cpu_set
            && p != before.ctn_mp.spec_index(target).view_rodata().view().cpu_set ==> after.cpu_set_mp.spec_index(p).locking_thread() == before.cpu_set_mp.spec_index(p).locking_thread(),
        forall|p: RwLockCpuSetPtr| #![trigger after.cpu_set_mp.spec_index(p)] before.cpu_set_mp.dom().contains(p) ==> after.cpu_set_mp.spec_index(p).being_killed() == before.cpu_set_mp.spec_index(p).being_killed(),
        after.ctn_mp.dom() == before.ctn_mp.dom(),
        forall|c: RwLockContainerPtr| #![trigger after.ctn_mp.spec_index(c)] before.ctn_mp.dom().contains(c) ==> {
            &&& after.ctn_mp.spec_index(c).view_rodata() == before.ctn_mp.spec_index(c).view_rodata()
            &&& after.ctn_mp.spec_index(c).view_ghost() == before.ctn_mp.spec_index(c).view_ghost()
            &&& after.ctn_mp.spec_index(c).locking_thread() == before.ctn_mp.spec_index(c).locking_thread()
            &&& after.ctn_mp.spec_index(c).write_owner_u() == before.ctn_mp.spec_index(c).write_owner_u()
            &&& after.ctn_mp.spec_index(c).being_killed() == before.ctn_mp.spec_index(c).being_killed()
            &&& after.ctn_mp.spec_index(c).view() == (Container { owned_pgs: after.ctn_mp.spec_index(c).view().owned_pgs, ..before.ctn_mp.spec_index(c).view() })
            &&& after.ctn_mp.spec_index(c).view().owned_pgs.view() == if c == source { before.ctn_mp.spec_index(c).view().owned_pgs.view().remove(page) }
                else if c == target { before.ctn_mp.spec_index(c).view().owned_pgs.view().insert(page) } else { before.ctn_mp.spec_index(c).view().owned_pgs.view() }
        },
    ensures
        ({
            let a = kernel_k_to_kernel_u(*before);
            kernel_k_to_kernel_u(*after).ctn_mp == a.ctn_mp.insert(source, ContainerU {
                cpu_set_lock: LockStateU::Unlocked, owned_pgs: a.ctn_mp[source].owned_pgs.remove(page), ..a.ctn_mp[source]
            }).insert(target, ContainerU { cpu_set_lock: LockStateU::Unlocked, owned_pgs: a.ctn_mp[target].owned_pgs.insert(page), ..a.ctn_mp[target] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(before); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(after);
    let a = kernel_k_to_kernel_u(*before);
    let b = kernel_k_to_kernel_u(*after);
    container_cpu_set_wf_container_at(before.ctn_mp, before.cpu_set_mp, source); container_cpu_set_wf_container_at(before.ctn_mp, before.cpu_set_mp, target);
    let x = ContainerU { cpu_set_lock: LockStateU::Unlocked, owned_pgs: a.ctn_mp[source].owned_pgs.remove(page), ..a.ctn_mp[source] };
    let y = ContainerU { cpu_set_lock: LockStateU::Unlocked, owned_pgs: a.ctn_mp[target].owned_pgs.insert(page), ..a.ctn_mp[target] };
    assert(b.ctn_mp[source] == x) by { kernel_container_projection_at(before, source); kernel_container_projection_at(after, source); container_scheduler_wf_container_at(before.ctn_mp, before.sched_mp, source); };
    assert(b.ctn_mp[target] == y) by { kernel_container_projection_at(before, target); kernel_container_projection_at(after, target); container_scheduler_wf_container_at(before.ctn_mp, before.sched_mp, target); };
    assert_maps_equal!(b.ctn_mp, a.ctn_mp.insert(source, x).insert(target, y), c => {
        if before.ctn_mp.dom().contains(c) && c != source && c != target {
            kernel_container_projection_at(before, c); kernel_container_projection_at(after, c);
            container_scheduler_wf_container_at(before.ctn_mp, before.sched_mp, c); container_cpu_set_wf_container_at(before.ctn_mp, before.cpu_set_mp, c);
        }
    });
}

/// Replacing thread `thread`'s syscall progress, every other thread unchanged, projects to that thread-map update.
pub proof fn kernel_thread_progress_changed_implies_u_thread_map(pre: &KernelK, post: &KernelK, thread: RwLockThreadPtr)
    requires
        pre.thrd_mp.dom().contains(thread),
        post.cpu_regs.view().view() == pre.cpu_regs.view().view(),
        post.cpu_fp.view().view() == pre.cpu_fp.view().view(),
        post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thread),
        post.thrd_mp.spec_index(thread).view() == (Thread { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress, exited: post.thrd_mp.spec_index(thread).view().exited, ..pre.thrd_mp.spec_index(thread).view() }),
        post.thrd_mp.spec_index(thread).locking_thread() == pre.thrd_mp.spec_index(thread).locking_thread(),
        post.thrd_mp.spec_index(thread).being_killed() == pre.thrd_mp.spec_index(thread).being_killed(),
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*post).thrd_mp == a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] })
        }),
{
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    assert_maps_equal!(b.thrd_mp, a.thrd_mp.insert(thread, ThreadU { syscall_progress: post.thrd_mp.spec_index(thread).view().syscall_progress.view(), ..a.thrd_mp[thread] }), t => {
        if t != thread && post.thrd_mp.dom().contains(t) && pre.thrd_mp.dom().contains(t) { kernel_thread_unchanged_implies_u_thread_unchanged_at(pre, post, t); } else {
            if pre.thrd_mp.dom().contains(t) { kernel_thread_projection_at(pre, t); kernel_thread_projection_at(post, t); }
        }
    });
}

/// Write-locking process `process`'s page table and IOMMU table by cpu `cpu_id` when `lock`, else unlocking them, changing only its K-only
/// state and keeping every other process and table lock state, projects to that process-map update.
pub proof fn kernel_process_tables_lock_state_changed_implies_u_process_map(pre: &KernelK, post: &KernelK, process: RwLockProcessPtr, pagetable: RwLockPageTableRoot, lock: bool, cpu_id: CpuId)
    requires
        process_objects_wf(post.prc_mp),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        pre.prc_mp.dom().contains(process),
        !pre.prc_mp.spec_index(process).view().zombie,
        pre.prc_mp.spec_index(process).view().pt_ptr == pagetable,
        post.prc_mp.unchanged_except(&pre.prc_mp, process),
        post.prc_mp.spec_index(process).view() == (Process { state: post.prc_mp.spec_index(process).view().state, ..pre.prc_mp.spec_index(process).view() }),
        post.prc_mp.spec_index(process).view_rodata() == pre.prc_mp.spec_index(process).view_rodata(),
        post.prc_mp.spec_index(process).view_ghost() == pre.prc_mp.spec_index(process).view_ghost(),
        post.prc_mp.spec_index(process).locking_thread() == pre.prc_mp.spec_index(process).locking_thread(),
        post.prc_mp.spec_index(process).being_killed() == pre.prc_mp.spec_index(process).being_killed(),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        post.pt_lower == pre.pt_lower,
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)] pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).view().higher == pre.pt_mp.spec_index(p).view().higher
            &&& p != pagetable ==> post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
        },
        lock ==> post.pt_mp.spec_index(pagetable).wlocked_by_thread(cpu_id),
        !lock ==> post.pt_mp.spec_index(pagetable).locking_thread() is None,
        post.it_mp.dom() == pre.it_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)] pre.it_mp.dom().contains(p) ==> {
            &&& post.it_mp.spec_index(p).view() == pre.it_mp.spec_index(p).view()
            &&& Some(p) != pre.prc_mp.spec_index(process).view().it_ptr ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
        },
        pre.prc_mp.spec_index(process).view().it_ptr is Some && lock ==> post.it_mp.spec_index(pre.prc_mp.spec_index(process).view().it_ptr->Some_0).wlocked_by_thread(cpu_id),
        pre.prc_mp.spec_index(process).view().it_ptr is Some && !lock ==> post.it_mp.spec_index(pre.prc_mp.spec_index(process).view().it_ptr->Some_0).locking_thread() is None,
    ensures
        ({
            let a = kernel_k_to_kernel_u(*pre);
            let process_u = a.prc_mp[process];
            let state = if lock { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
            kernel_k_to_kernel_u(*post).prc_mp == a.prc_mp.insert(process, ProcessU {
                pt: Some(PageTableU { lock_state: state, ..process_u.pt->Some_0 }),
                it: match process_u.it { Some(t) => Some(PageTableU { lock_state: state, ..t }), None => None },
                ..process_u
            })
        }),
{
    hide(Map::filter_keys);
    kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(pre); kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(post);
    let a = kernel_k_to_kernel_u(*pre);
    let b = kernel_k_to_kernel_u(*post);
    let process_u = a.prc_mp[process];
    let state = if lock { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
    let new_process_u = ProcessU {
        pt: Some(PageTableU { lock_state: state, ..process_u.pt->Some_0 }),
        it: match process_u.it { Some(t) => Some(PageTableU { lock_state: state, ..t }), None => None },
        ..process_u
    };
    kernel_process_projection_at(pre, process);
    assert_maps_equal!(b.prc_mp, a.prc_mp.insert(process, new_process_u), p => {
        if pre.prc_mp.dom().contains(p) { kernel_process_projection_at(pre, p); } if post.prc_mp.dom().contains(p) { kernel_process_projection_at(post, p); }
        process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, p); process_pagetable_wf_process_at(post.prc_mp, post.pt_mp, process);
        process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, p); process_iommu_table_wf_process_at(post.prc_mp, post.it_mp, process);
    });
}
} // verus!
