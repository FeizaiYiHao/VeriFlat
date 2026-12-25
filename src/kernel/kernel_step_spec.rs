use vstd::prelude::*;
use crate::*;

/// User-level step relations: how one recorded step changes the user projection `KernelU`.
pub mod kernel_u_steps;
/// User-level clauses shared by several syscalls' step relations.
pub mod kernel_u_syscall_common;
/// User-level steps that write-lock the running process's container in a call's first section and release it.
pub mod kernel_u_container_lock;
/// Kernel-level field relations of the context-switch, rebalance, and IPC steps.
pub mod kernel_schedule_ipc_fields;

pub use kernel_u_steps::*;
pub use kernel_u_syscall_common::*;
pub use kernel_u_container_lock::*;
pub use kernel_schedule_ipc_fields::*;

verus! {
#[verifier::opaque]
pub open spec fn kernel_endpoint_nonlock_fields_unchanged(pre: EndpointLockedMap, post: EndpointLockedMap) -> bool {
    &&& post.dom() == pre.dom()
    &&& forall|e: RwLockEndpointPtr| #![trigger post.spec_index(e)]
        pre.dom().contains(e) ==> {
            let a = pre.spec_index(e);
            let b = post.spec_index(e);
            &&& b.view().queue.view() == a.view().queue.view()
            &&& b.view().queue_state == a.view().queue_state
            &&& b.view().owning_thrds.view() == a.view().owning_thrds.view()
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
}

#[verifier::opaque]
pub open spec fn kernel_pagetable_nonlock_fields_unchanged(pre_pt: PageTableLockedMap, pre_lower: PageTableLowerMap, post_pt: PageTableLockedMap, post_lower: PageTableLowerMap) -> bool {
    &&& post_pt.dom() == pre_pt.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post_pt, post_lower, p)]
        pre_pt.dom().contains(p) ==> {
            let before = whole_pagetable(pre_pt, pre_lower, p);
            let after = whole_pagetable(post_pt, post_lower, p);
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
            &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
            &&& after.higher.pci.mapping_counts() == before.higher.pci.mapping_counts()
        }
}

#[verifier::opaque]
pub open spec fn kernel_iommu_table_nonlock_fields_unchanged(pre: IommuTableLockedMap, post: IommuTableLockedMap) -> bool {
    &&& post.dom() == pre.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.spec_index(p)]
        pre.dom().contains(p) ==> {
            let before = pre.spec_index(p).view();
            let after = post.spec_index(p).view();
            &&& after.did == before.did
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
        }
}

#[verifier::opaque]
pub open spec fn kernel_cpu_nonlock_fields_unchanged(pre: CpuLockedArray, post: CpuLockedArray) -> bool {
    &&& forall|i: CpuId| #![trigger post.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.spec_index(i).value.view().view().owning_ctn == pre.spec_index(i).value.view().view().owning_ctn
            &&& post.spec_index(i).value.view().view().state == pre.spec_index(i).value.view().view().state
            &&& post.spec_index(i).value.view().view().current_prc == pre.spec_index(i).value.view().view().current_prc
            &&& post.spec_index(i).value.view().view().current_thrd == pre.spec_index(i).value.view().view().current_thrd
            &&& post.spec_index(i).value.killer_info() == pre.spec_index(i).value.killer_info()
            &&& post.spec_index(i).value.view().view().current_pcid == pre.spec_index(i).value.view().view().current_pcid
        }
}

#[verifier::opaque]
pub open spec fn kernel_process_nonlock_fields_unchanged(pre: ProcessLockedMap, post: ProcessLockedMap) -> bool {
    &&& post.dom() == pre.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.spec_index(p)]
        pre.dom().contains(p) ==> {
            &&& post.spec_index(p).view().zombie == pre.spec_index(p).view().zombie
            &&& post.spec_index(p).view().pt_ptr == pre.spec_index(p).view().pt_ptr
            &&& post.spec_index(p).view().it_ptr == pre.spec_index(p).view().it_ptr
            &&& post.spec_index(p).view().quota_4k == pre.spec_index(p).view().quota_4k
            &&& post.spec_index(p).view().quota_2m == pre.spec_index(p).view().quota_2m
            &&& post.spec_index(p).view().quota_1g == pre.spec_index(p).view().quota_1g
            &&& post.spec_index(p).view().children.view() == pre.spec_index(p).view().children.view()
            &&& post.spec_index(p).view_rodata().view().parent == pre.spec_index(p).view_rodata().view().parent
            &&& post.spec_index(p).view_rodata().view().depth == pre.spec_index(p).view_rodata().view().depth
            &&& post.spec_index(p).view_rodata().view().pcid == pre.spec_index(p).view_rodata().view().pcid
            &&& post.spec_index(p).view_rodata().view().owning_ctn == pre.spec_index(p).view_rodata().view().owning_ctn
            &&& post.spec_index(p).view().uppertree_seq.view() == pre.spec_index(p).view().uppertree_seq.view()
            &&& post.spec_index(p).view_ghost().subtree_set.view() == pre.spec_index(p).view_ghost().subtree_set.view()
            &&& post.spec_index(p).being_killed() == pre.spec_index(p).being_killed()
            &&& post.spec_index(p).view().owned_thrds.view() == pre.spec_index(p).view().owned_thrds.view()
        }
}

#[verifier::opaque]
pub open spec fn kernel_thread_nonlock_fields_unchanged(pre: ThreadLockedMap, post: ThreadLockedMap) -> bool {
    &&& post.dom() == pre.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.spec_index(t)]
        pre.dom().contains(t) ==> {
            &&& post.spec_index(t).view().state == pre.spec_index(t).view().state
            &&& post.spec_index(t).view().caller == pre.spec_index(t).view().caller
            &&& post.spec_index(t).view().callee == pre.spec_index(t).view().callee
            &&& post.spec_index(t).view().owning_ctn == pre.spec_index(t).view().owning_ctn
            &&& post.spec_index(t).view().owning_prc == pre.spec_index(t).view().owning_prc
            &&& post.spec_index(t).view().last_cpu == pre.spec_index(t).view().last_cpu
            &&& post.spec_index(t).view().quota_4k == pre.spec_index(t).view().quota_4k
            &&& post.spec_index(t).view().quota_2m == pre.spec_index(t).view().quota_2m
            &&& post.spec_index(t).view().quota_1g == pre.spec_index(t).view().quota_1g
            &&& post.spec_index(t).view().edp_descriptors.view() == pre.spec_index(t).view().edp_descriptors.view()
            &&& post.spec_index(t).view().blocking_edp_ptr == pre.spec_index(t).view().blocking_edp_ptr
            &&& post.spec_index(t).view().ipc_payload == pre.spec_index(t).view().ipc_payload
            &&& post.spec_index(t).view().pager_edp_idx == pre.spec_index(t).view().pager_edp_idx
            &&& post.spec_index(t).view().pending_ret == pre.spec_index(t).view().pending_ret
            &&& post.spec_index(t).view().trap_frame == pre.spec_index(t).view().trap_frame
            &&& post.spec_index(t).view().uses_fp == pre.spec_index(t).view().uses_fp
            &&& post.spec_index(t).view().fp_area == pre.spec_index(t).view().fp_area
            &&& post.spec_index(t).view().syscall_progress == pre.spec_index(t).view().syscall_progress
            &&& post.spec_index(t).being_killed() == pre.spec_index(t).being_killed()
        }
}

#[verifier::opaque]
pub open spec fn kernel_cpu_process_thread_nonlock_fields_unchanged(pre: &KernelK, post: &KernelK) -> bool {
    &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp)
    &&& kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr)
    &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
    &&& kernel_thread_nonlock_fields_unchanged(pre.thrd_mp, post.thrd_mp)
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& forall|c: CpuId, p: Pcid| #![trigger post.pcid_needflush.spec_index(c, p)] index_valid(NUM_CPUS, c) && pcid_valid(p)
        ==> post.pcid_needflush.spec_index(c, p).view().needflush == pre.pcid_needflush.spec_index(c, p).view().needflush
}

/// Every container field other than its own lock mode is unchanged, including the lock mode of its cpu set.
#[verifier::opaque]
pub open spec fn kernel_container_nonlock_fields_and_quotas_unchanged(pre: &KernelK, post: &KernelK) -> bool {
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
            == scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.cpu_set_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().cpu_set)]
        pre.ctn_mp.dom().contains(c) ==> {
            let b = post.cpu_set_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().cpu_set);
            let a = pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().cpu_set);
            &&& b.lock_state_u() == a.lock_state_u()
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))]
        pre.ctn_mp.dom().contains(c) ==> cpu_offline_requests_of(post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))) == cpu_offline_requests_of(pre.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c)))
}

#[verifier::opaque]
pub open spec fn kernel_container_quota_4k_changed(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    &&& *post == (KernelK { cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, allc_4k_mp: post.allc_4k_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) ==>
        post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
    &&& kernel_thread_nonlock_fields_unchanged(pre.thrd_mp, post.thrd_mp)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int + if c == ctn_ptr { delta } else { 0 }
}

#[verifier::opaque]
pub open spec fn kernel_container_quota_2m_changed(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    &&& *post == (KernelK { cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, allc_2m_mp: post.allc_2m_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) ==>
        post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
    &&& kernel_thread_nonlock_fields_unchanged(pre.thrd_mp, post.thrd_mp)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int + if c == ctn_ptr { delta } else { 0 }
}

#[verifier::opaque]
pub open spec fn kernel_container_quota_1g_changed(pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    &&& *post == (KernelK { cpu_op: post.cpu_op, thrd_mp: post.thrd_mp, allc_1g_mp: post.allc_1g_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) ==>
        post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
    &&& kernel_thread_nonlock_fields_unchanged(pre.thrd_mp, post.thrd_mp)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int + if c == ctn_ptr { delta } else { 0 }
}

/// One staging-thread quota funds a new scheduled thread of `prc_ptr` and `ctn_ptr`, which uses floating point when `uses_fp`,
/// and the staging thread's progress becomes `staging_progress`. When the staging thread belongs to another process,
/// the window locks of that process's and `prc_ptr`'s page tables may change.
#[verifier::opaque]
pub open spec fn kernel_new_thread_fields(
    pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, cpu_id: CpuId, new_thrd_ptr: RwLockThreadPtr, initial_regs: Registers, uses_fp: bool,
    initial_endpoint: Option<RwLockEndpointPtr>, staging_progress: Option<SyscallProgress>,
) -> bool {
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.edp_mp.dom() == pre.edp_mp.dom()
    &&& initial_endpoint.is_some() ==> pre.edp_mp.dom().contains(initial_endpoint->Some_0)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> {
            let a = pre.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == a.view().queue.view()
            &&& b.view().queue_state == a.view().queue_state
            &&& b.view().owning_thrds.view() == if initial_endpoint == Some(e) {
                a.view().owning_thrds.view().insert((new_thrd_ptr, 0usize))
            } else { a.view().owning_thrds.view() }
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& pre.thrd_mp.dom().contains(staging_thrd_ptr)
    &&& !pre.thrd_mp.dom().contains(new_thrd_ptr)
    &&& pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k > 0
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            &&& post.ctn_mp.spec_index(c).view() == pre.ctn_mp.spec_index(c).view()
            &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
            &&& post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
            &&& post.ctn_mp.spec_index(c).view_ghost().subtree_set == pre.ctn_mp.spec_index(c).view_ghost().subtree_set
            &&& post.ctn_mp.spec_index(c).view_ghost().owned_prcs == pre.ctn_mp.spec_index(c).view_ghost().owned_prcs
            &&& post.ctn_mp.spec_index(c).view_ghost().owned_edps == pre.ctn_mp.spec_index(c).view_ghost().owned_edps
            &&& post.ctn_mp.spec_index(c).view_ghost().owned_thrds.view() == if c == ctn_ptr { pre.ctn_mp.spec_index(c).view_ghost().owned_thrds.view().insert(new_thrd_ptr) }
                    else { pre.ctn_mp.spec_index(c).view_ghost().owned_thrds.view() }
            &&& post.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
        }
    &&& forall|s: RwLockSchedulerPtr| #![trigger post.sched_mp.spec_index(s)]
        post.sched_mp.dom().contains(s) ==> scheduler_shards_of(post.sched_mp.spec_index(s)) == if s == pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().sched_ptr {
            scheduler_shards_of(pre.sched_mp.spec_index(s)).update(cpu_id as int, scheduler_shards_of(pre.sched_mp.spec_index(s)).spec_index(cpu_id as int).push(new_thrd_ptr))
        } else { scheduler_shards_of(pre.sched_mp.spec_index(s)) }
    &&& post.allc_4k_mp == pre.allc_4k_mp
    &&& post.allc_2m_mp == pre.allc_2m_mp
    &&& post.allc_1g_mp == pre.allc_1g_mp
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& forall|p: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), p)]
        pre.pt_mp.dom().contains(p) && (pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_prc == prc_ptr || p != pre.prc_mp.spec_index(prc_ptr).view().pt_ptr
            && p != pre.prc_mp.spec_index(pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_prc).view().pt_ptr)
        ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
    &&& post.it_mp.dom() == pre.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> {
            &&& post.it_mp.spec_index(p).view().did == pre.it_mp.spec_index(p).view().did
            &&& post.it_mp.spec_index(p).view().mapping_4k() == pre.it_mp.spec_index(p).view().mapping_4k()
        }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == if p == prc_ptr { pre.prc_mp.spec_index(p).view().owned_thrds.view().push(new_thrd_ptr) } else { pre.prc_mp.spec_index(p).view().owned_thrds.view() }
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom().insert(new_thrd_ptr)
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == if t == staging_thrd_ptr { pre.thrd_mp.spec_index(t).view().quota_4k - 1 } else { pre.thrd_mp.spec_index(t).view().quota_4k as int }
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress.view() == if t == staging_thrd_ptr { staging_progress } else { pre.thrd_mp.spec_index(t).view().syscall_progress.view() }
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().state == (ThreadState::SCHEDULED { cpu_id })
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().last_cpu == cpu_id
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().caller == None
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().callee == None
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().owning_ctn == ctn_ptr
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().owning_prc == prc_ptr
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().quota_4k == 0
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().quota_2m == 0
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().quota_1g == 0
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().edp_descriptors.view() == Seq::new(MAX_NUM_ENDPOINT_DESCRIPTORS as nat, |i: int| if i == 0 { initial_endpoint } else { None })
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().blocking_edp_ptr == None
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().ipc_payload == IpcPayload::Empty
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().pager_edp_idx is None
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().pending_ret == None
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().syscall_progress.view() is None
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().trap_frame.view() == Some(initial_regs)
    &&& post.thrd_mp.spec_index(new_thrd_ptr).view().uses_fp == uses_fp
    &&& uses_fp ==> post.thrd_mp.spec_index(new_thrd_ptr).view().fp_area.view() == fp_init_state()
    &&& !post.thrd_mp.spec_index(new_thrd_ptr).being_killed()
}

#[verifier::opaque]
pub open spec fn kernel_thread_state_changed(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr) -> bool {
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& post.thrd_mp.dom().contains(thrd_ptr)
    &&& pre.thrd_mp.spec_index(thrd_ptr).view().state != post.thrd_mp.spec_index(thrd_ptr).view().state
}

#[verifier::opaque]
pub open spec fn kernel_thread_quota_4k_changed(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& post.thrd_mp.dom().contains(thrd_ptr)
    &&& post.thrd_mp.spec_index(thrd_ptr).view().state == pre.thrd_mp.spec_index(thrd_ptr).view().state
    &&& post.thrd_mp.spec_index(thrd_ptr).view().caller == pre.thrd_mp.spec_index(thrd_ptr).view().caller
    &&& post.thrd_mp.spec_index(thrd_ptr).view().callee == pre.thrd_mp.spec_index(thrd_ptr).view().callee
    &&& post.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn
    &&& post.thrd_mp.spec_index(thrd_ptr).view().owning_prc == pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc
    &&& post.thrd_mp.spec_index(thrd_ptr).view().last_cpu == pre.thrd_mp.spec_index(thrd_ptr).view().last_cpu
    &&& post.thrd_mp.spec_index(thrd_ptr).view().quota_4k as int == pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k as int + delta
    &&& post.thrd_mp.spec_index(thrd_ptr).view().quota_2m == pre.thrd_mp.spec_index(thrd_ptr).view().quota_2m
    &&& post.thrd_mp.spec_index(thrd_ptr).view().quota_1g == pre.thrd_mp.spec_index(thrd_ptr).view().quota_1g
    &&& post.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view() == pre.thrd_mp.spec_index(thrd_ptr).view().edp_descriptors.view()
    &&& post.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr == pre.thrd_mp.spec_index(thrd_ptr).view().blocking_edp_ptr
    &&& post.thrd_mp.spec_index(thrd_ptr).view().ipc_payload == pre.thrd_mp.spec_index(thrd_ptr).view().ipc_payload
    &&& post.thrd_mp.spec_index(thrd_ptr).view().pager_edp_idx == pre.thrd_mp.spec_index(thrd_ptr).view().pager_edp_idx
    &&& post.thrd_mp.spec_index(thrd_ptr).view().pending_ret == pre.thrd_mp.spec_index(thrd_ptr).view().pending_ret
    &&& post.thrd_mp.spec_index(thrd_ptr).view().trap_frame == pre.thrd_mp.spec_index(thrd_ptr).view().trap_frame
    &&& post.thrd_mp.spec_index(thrd_ptr).view().uses_fp == pre.thrd_mp.spec_index(thrd_ptr).view().uses_fp
    &&& post.thrd_mp.spec_index(thrd_ptr).view().fp_area == pre.thrd_mp.spec_index(thrd_ptr).view().fp_area
    &&& post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed()
}

#[verifier::opaque]
pub open spec fn kernel_container2process_quota_4k_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let container = pre.ctn_mp.spec_index(ctn_ptr);
    let process = pre.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& container.locking_thread() is None
    &&& !container.being_killed()
    &&& !container.view().zombie
    &&& pre.allc_4k_mp.spec_index(container.view_rodata().view().allc_ptr_4k).quota.view().view() >= delta
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_4k + delta <= usize::MAX
    &&& delta > 0
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e).locking_thread() == pre.edp_mp.spec_index(e).locking_thread()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.locking_thread() == a.locking_thread()
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
            == scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int - if c == ctn_ptr { delta } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
            let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& after.lower.pt_window_locks == before.lower.pt_window_locks
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
            &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
            &&& after.higher.pci.mapping_counts() == before.higher.pci.mapping_counts()
        }
    &&& post.it_mp.dom() == pre.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> {
            let before = pre.it_mp.spec_index(p).view();
            let after = post.it_mp.spec_index(p).view();
            &&& post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
            &&& after.did == before.did
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
        }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k as int == pre.prc_mp.spec_index(p).view().quota_4k as int + if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` gives `delta` 4K quota back to its live container; the container's 4K
/// allocator quota and the process's `quota_4k` change and every other user field is preserved.
#[verifier::opaque]
pub open spec fn kernel_process2container_quota_4k_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let container = pre.ctn_mp.spec_index(ctn_ptr);
    let process = pre.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& container.locking_thread() is None
    &&& !container.being_killed()
    &&& !container.view().zombie
    &&& pre.allc_4k_mp.spec_index(container.view_rodata().view().allc_ptr_4k).quota.view().view() + delta <= usize::MAX
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_4k >= delta
    &&& delta > 0
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e).locking_thread() == pre.edp_mp.spec_index(e).locking_thread()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.locking_thread() == a.locking_thread()
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
            == scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int + if c == ctn_ptr { delta } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
            let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& after.lower.pt_window_locks == before.lower.pt_window_locks
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
            &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
            &&& after.higher.pci.mapping_counts() == before.higher.pci.mapping_counts()
        }
    &&& post.it_mp.dom() == pre.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> {
            let before = pre.it_mp.spec_index(p).view();
            let after = post.it_mp.spec_index(p).view();
            &&& post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
            &&& after.did == before.did
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
        }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k as int == pre.prc_mp.spec_index(p).view().quota_4k as int - if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` takes `delta` 2M quota from its live container; the container's 2M
/// allocator quota and the process's `quota_2m` change and every other user field is preserved.
#[verifier::opaque]
pub open spec fn kernel_container2process_quota_2m_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let container = pre.ctn_mp.spec_index(ctn_ptr);
    let process = pre.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& container.locking_thread() is None
    &&& !container.being_killed()
    &&& !container.view().zombie
    &&& pre.allc_2m_mp.spec_index(container.view_rodata().view().allc_ptr_2m).quota.view().view() >= delta
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_2m + delta <= usize::MAX
    &&& delta > 0
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e).locking_thread() == pre.edp_mp.spec_index(e).locking_thread()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.locking_thread() == a.locking_thread()
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
            == scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int - if c == ctn_ptr { delta } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
            let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& after.lower.pt_window_locks == before.lower.pt_window_locks
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
            &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
            &&& after.higher.pci.mapping_counts() == before.higher.pci.mapping_counts()
        }
    &&& post.it_mp.dom() == pre.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> {
            let before = pre.it_mp.spec_index(p).view();
            let after = post.it_mp.spec_index(p).view();
            &&& post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
            &&& after.did == before.did
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
        }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_2m as int == pre.prc_mp.spec_index(p).view().quota_2m as int + if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` gives `delta` 2M quota back to its live container; the container's 2M
/// allocator quota and the process's `quota_2m` change and every other user field is preserved.
#[verifier::opaque]
pub open spec fn kernel_process2container_quota_2m_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let container = pre.ctn_mp.spec_index(ctn_ptr);
    let process = pre.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& container.locking_thread() is None
    &&& !container.being_killed()
    &&& !container.view().zombie
    &&& pre.allc_2m_mp.spec_index(container.view_rodata().view().allc_ptr_2m).quota.view().view() + delta <= usize::MAX
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_2m >= delta
    &&& delta > 0
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e).locking_thread() == pre.edp_mp.spec_index(e).locking_thread()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.locking_thread() == a.locking_thread()
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
            == scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int + if c == ctn_ptr { delta } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
            let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& after.lower.pt_window_locks == before.lower.pt_window_locks
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
            &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
            &&& after.higher.pci.mapping_counts() == before.higher.pci.mapping_counts()
        }
    &&& post.it_mp.dom() == pre.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> {
            let before = pre.it_mp.spec_index(p).view();
            let after = post.it_mp.spec_index(p).view();
            &&& post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
            &&& after.did == before.did
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
        }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_2m as int == pre.prc_mp.spec_index(p).view().quota_2m as int - if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` takes `delta` 1G quota from its live container; the container's 1G allocator quota and the process's `quota_1g` change and every other user field is preserved.
#[verifier::opaque]
pub open spec fn kernel_container2process_quota_1g_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let container = pre.ctn_mp.spec_index(ctn_ptr);
    let process = pre.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& container.locking_thread() is None
    &&& !container.being_killed()
    &&& !container.view().zombie
    &&& pre.allc_1g_mp.spec_index(container.view_rodata().view().allc_ptr_1g).quota.view().view() >= delta
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_1g + delta <= usize::MAX
    &&& delta > 0
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e).locking_thread() == pre.edp_mp.spec_index(e).locking_thread()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.locking_thread() == a.locking_thread()
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
            == scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int - if c == ctn_ptr { delta } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
            let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& after.lower.pt_window_locks == before.lower.pt_window_locks
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
            &&& after.higher.pci.mapping_counts() == before.higher.pci.mapping_counts()
            &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
        }
    &&& post.it_mp.dom() == pre.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> {
            let before = pre.it_mp.spec_index(p).view();
            let after = post.it_mp.spec_index(p).view();
            &&& post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
            &&& after.did == before.did
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
        }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_1g as int == pre.prc_mp.spec_index(p).view().quota_1g as int + if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` gives `delta` 1G quota back to its live container; the container's 1G allocator quota and the process's `quota_1g` change and every other user field is preserved.
#[verifier::opaque]
pub open spec fn kernel_process2container_quota_1g_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let container = pre.ctn_mp.spec_index(ctn_ptr);
    let process = pre.prc_mp.spec_index(prc_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.owning_ctn == ctn_ptr
    &&& container.locking_thread() is None
    &&& !container.being_killed()
    &&& !container.view().zombie
    &&& pre.allc_1g_mp.spec_index(container.view_rodata().view().allc_ptr_1g).quota.view().view() + delta <= usize::MAX
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_1g >= delta
    &&& delta > 0
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> post.edp_mp.spec_index(e).locking_thread() == pre.edp_mp.spec_index(e).locking_thread()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.locking_thread() == a.locking_thread()
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
            == scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr))
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int + if c == ctn_ptr { delta } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& post.pt_mp.dom() == pre.pt_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            let before = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p);
            let after = whole_pagetable(post.pt_mp, post.pt_lower.view(), p);
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& after.lower.pt_window_locks == before.lower.pt_window_locks
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
            &&& after.mapping_1g().filter_keys(|va: VAddr| after.mapping_1g().spec_index(va).present) == before.mapping_1g().filter_keys(|va: VAddr| before.mapping_1g().spec_index(va).present)
            &&& after.higher.pci.mapping_counts() == before.higher.pci.mapping_counts()
            &&& after.mapping_2m().filter_keys(|va: VAddr| after.mapping_2m().spec_index(va).present) == before.mapping_2m().filter_keys(|va: VAddr| before.mapping_2m().spec_index(va).present)
        }
    &&& post.it_mp.dom() == pre.it_mp.dom()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> {
            let before = pre.it_mp.spec_index(p).view();
            let after = post.it_mp.spec_index(p).view();
            &&& post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
            &&& after.did == before.did
            &&& after.mapping_4k().filter_keys(|va: VAddr| after.mapping_4k().spec_index(va).present) == before.mapping_4k().filter_keys(|va: VAddr| before.mapping_4k().spec_index(va).present)
        }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_1g as int == pre.prc_mp.spec_index(p).view().quota_1g as int - if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` moves `delta` 4K quota to its live running thread; only the cpu,
/// process, and thread maps change, and each changed entry keeps its lock state and every other user field.
#[verifier::opaque]
pub open spec fn kernel_process2thread_quota_4k_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let process = pre.prc_mp.spec_index(prc_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_4k >= delta
    &&& thread.locking_thread() is None
    &&& !thread.being_killed()
    &&& thread.view().quota_4k + delta <= usize::MAX
    &&& delta > 0
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k as int == pre.prc_mp.spec_index(p).view().quota_4k as int - if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k as int == pre.thrd_mp.spec_index(t).view().quota_4k as int + if t == thrd_ptr { delta } else { 0 }
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live running thread on `cpu_id` gives `delta` 4K quota back to its live process; only the cpu,
/// process, and thread maps change, and each changed entry keeps its lock state and every other user field.
#[verifier::opaque]
pub open spec fn kernel_thread2process_quota_4k_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let process = pre.prc_mp.spec_index(prc_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_4k + delta <= usize::MAX
    &&& thread.locking_thread() is None
    &&& !thread.being_killed()
    &&& thread.view().quota_4k >= delta
    &&& delta > 0
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k as int == pre.prc_mp.spec_index(p).view().quota_4k as int + if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k as int == pre.thrd_mp.spec_index(t).view().quota_4k as int - if t == thrd_ptr { delta } else { 0 }
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` moves `delta` 2M quota to its live running thread; only the cpu,
/// process, and thread maps change, and each changed entry keeps its lock state and every other user field.
#[verifier::opaque]
pub open spec fn kernel_process2thread_quota_2m_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let process = pre.prc_mp.spec_index(prc_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_2m >= delta
    &&& thread.locking_thread() is None
    &&& !thread.being_killed()
    &&& thread.view().quota_2m + delta <= usize::MAX
    &&& delta > 0
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_2m as int == pre.prc_mp.spec_index(p).view().quota_2m as int - if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m as int == pre.thrd_mp.spec_index(t).view().quota_2m as int + if t == thrd_ptr { delta } else { 0 }
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live running thread on `cpu_id` gives `delta` 2M quota back to its live process; only the cpu,
/// process, and thread maps change, and each changed entry keeps its lock state and every other user field.
#[verifier::opaque]
pub open spec fn kernel_thread2process_quota_2m_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let process = pre.prc_mp.spec_index(prc_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_2m + delta <= usize::MAX
    &&& thread.locking_thread() is None
    &&& !thread.being_killed()
    &&& thread.view().quota_2m >= delta
    &&& delta > 0
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_2m as int == pre.prc_mp.spec_index(p).view().quota_2m as int + if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_1g == pre.prc_mp.spec_index(p).view().quota_1g
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_2m as int == pre.thrd_mp.spec_index(t).view().quota_2m as int - if t == thrd_ptr { delta } else { 0 }
            &&& post.thrd_mp.spec_index(t).view().quota_1g == pre.thrd_mp.spec_index(t).view().quota_1g
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live process running on `cpu_id` moves `delta` 1G quota to its live running thread; only the cpu, process, and thread maps change, and each changed entry keeps its lock state and every other user field.
#[verifier::opaque]
pub open spec fn kernel_process2thread_quota_1g_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let process = pre.prc_mp.spec_index(prc_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_1g >= delta
    &&& thread.locking_thread() is None
    &&& !thread.being_killed()
    &&& thread.view().quota_1g + delta <= usize::MAX
    &&& delta > 0
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_1g as int == pre.prc_mp.spec_index(p).view().quota_1g as int - if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_1g as int == pre.thrd_mp.spec_index(t).view().quota_1g as int + if t == thrd_ptr { delta } else { 0 }
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The live running thread on `cpu_id` gives `delta` 1G quota back to its live process; only the cpu, process, and thread maps change, and each changed entry keeps its lock state and every other user field.
#[verifier::opaque]
pub open spec fn kernel_thread2process_quota_1g_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let process = pre.prc_mp.spec_index(prc_ptr);
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& cpu.state is Running
    &&& cpu.current_prc == Some(prc_ptr)
    &&& cpu.current_thrd == Some(thrd_ptr)
    &&& process.locking_thread() is None
    &&& !process.being_killed()
    &&& process.view().quota_1g + delta <= usize::MAX
    &&& thread.locking_thread() is None
    &&& !thread.being_killed()
    &&& thread.view().quota_1g >= delta
    &&& delta > 0
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            &&& post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
            &&& post.cpu_arr.spec_index(i).value.view().view().owning_ctn == pre.cpu_arr.spec_index(i).value.view().view().owning_ctn
            &&& post.cpu_arr.spec_index(i).value.view().view().state == pre.cpu_arr.spec_index(i).value.view().view().state
            &&& post.cpu_arr.spec_index(i).value.view().view().current_prc == pre.cpu_arr.spec_index(i).value.view().view().current_prc
            &&& post.cpu_arr.spec_index(i).value.view().view().current_thrd == pre.cpu_arr.spec_index(i).value.view().view().current_thrd
            &&& post.cpu_arr.spec_index(i).value.view().view().current_pcid == pre.cpu_arr.spec_index(i).value.view().view().current_pcid
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> {
            &&& post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
            &&& post.prc_mp.spec_index(p).view().zombie == pre.prc_mp.spec_index(p).view().zombie
            &&& post.prc_mp.spec_index(p).view().pt_ptr == pre.prc_mp.spec_index(p).view().pt_ptr
            &&& post.prc_mp.spec_index(p).view().it_ptr == pre.prc_mp.spec_index(p).view().it_ptr
            &&& post.prc_mp.spec_index(p).view().quota_4k == pre.prc_mp.spec_index(p).view().quota_4k
            &&& post.prc_mp.spec_index(p).view().quota_1g as int == pre.prc_mp.spec_index(p).view().quota_1g as int + if p == prc_ptr { delta } else { 0 }
            &&& post.prc_mp.spec_index(p).view().quota_2m == pre.prc_mp.spec_index(p).view().quota_2m
            &&& post.prc_mp.spec_index(p).view().children.view() == pre.prc_mp.spec_index(p).view().children.view()
            &&& post.prc_mp.spec_index(p).view_rodata().view().parent == pre.prc_mp.spec_index(p).view_rodata().view().parent
            &&& post.prc_mp.spec_index(p).view_rodata().view().depth == pre.prc_mp.spec_index(p).view_rodata().view().depth
            &&& post.prc_mp.spec_index(p).view_rodata().view().pcid == pre.prc_mp.spec_index(p).view_rodata().view().pcid
            &&& post.prc_mp.spec_index(p).view_rodata().view().owning_ctn == pre.prc_mp.spec_index(p).view_rodata().view().owning_ctn
            &&& post.prc_mp.spec_index(p).view().uppertree_seq.view() == pre.prc_mp.spec_index(p).view().uppertree_seq.view()
            &&& post.prc_mp.spec_index(p).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p).view_ghost().subtree_set.view()
            &&& post.prc_mp.spec_index(p).being_killed() == pre.prc_mp.spec_index(p).being_killed()
            &&& post.prc_mp.spec_index(p).view().owned_thrds.view() == pre.prc_mp.spec_index(p).view().owned_thrds.view()
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            &&& post.thrd_mp.spec_index(t).locking_thread() == pre.thrd_mp.spec_index(t).locking_thread()
            &&& post.thrd_mp.spec_index(t).view().state == pre.thrd_mp.spec_index(t).view().state
            &&& post.thrd_mp.spec_index(t).view().caller == pre.thrd_mp.spec_index(t).view().caller
            &&& post.thrd_mp.spec_index(t).view().callee == pre.thrd_mp.spec_index(t).view().callee
            &&& post.thrd_mp.spec_index(t).view().owning_ctn == pre.thrd_mp.spec_index(t).view().owning_ctn
            &&& post.thrd_mp.spec_index(t).view().owning_prc == pre.thrd_mp.spec_index(t).view().owning_prc
            &&& post.thrd_mp.spec_index(t).view().last_cpu == pre.thrd_mp.spec_index(t).view().last_cpu
            &&& post.thrd_mp.spec_index(t).view().quota_4k == pre.thrd_mp.spec_index(t).view().quota_4k
            &&& post.thrd_mp.spec_index(t).view().quota_1g as int == pre.thrd_mp.spec_index(t).view().quota_1g as int - if t == thrd_ptr { delta } else { 0 }
            &&& post.thrd_mp.spec_index(t).view().quota_2m == pre.thrd_mp.spec_index(t).view().quota_2m
            &&& post.thrd_mp.spec_index(t).view().edp_descriptors.view() == pre.thrd_mp.spec_index(t).view().edp_descriptors.view()
            &&& post.thrd_mp.spec_index(t).view().blocking_edp_ptr == pre.thrd_mp.spec_index(t).view().blocking_edp_ptr
            &&& post.thrd_mp.spec_index(t).view().ipc_payload == pre.thrd_mp.spec_index(t).view().ipc_payload
            &&& post.thrd_mp.spec_index(t).view().pager_edp_idx == pre.thrd_mp.spec_index(t).view().pager_edp_idx
            &&& post.thrd_mp.spec_index(t).view().pending_ret == pre.thrd_mp.spec_index(t).view().pending_ret
            &&& post.thrd_mp.spec_index(t).view().trap_frame == pre.thrd_mp.spec_index(t).view().trap_frame
            &&& post.thrd_mp.spec_index(t).view().uses_fp == pre.thrd_mp.spec_index(t).view().uses_fp
            &&& post.thrd_mp.spec_index(t).view().fp_area == pre.thrd_mp.spec_index(t).view().fp_area
            &&& post.thrd_mp.spec_index(t).view().syscall_progress == pre.thrd_mp.spec_index(t).view().syscall_progress
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

#[verifier::opaque]
pub open spec fn kernel_process_added(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr) -> bool {
    &&& !pre.prc_mp.dom().contains(prc_ptr)
    &&& post.prc_mp.dom().contains(prc_ptr)
}

#[verifier::opaque]
pub open spec fn kernel_process_4k_mapping_changed(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, pt_ptr: RwLockPageTableRoot, va: VAddr) -> bool {
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& post.prc_mp.dom().contains(prc_ptr)
    &&& !pre.prc_mp.spec_index(prc_ptr).view().zombie
    &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
    &&& pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pt_ptr
    &&& post.prc_mp.spec_index(prc_ptr).view().pt_ptr == pt_ptr
    &&& pre.pt_mp.dom().contains(pt_ptr)
    &&& post.pt_mp.dom().contains(pt_ptr)
    &&& whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr).mapping_4k().filter_keys(|v: VAddr| whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr).mapping_4k().spec_index(v).present).dom().contains(va)
        != whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr).mapping_4k().filter_keys(|v: VAddr| whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr).mapping_4k().spec_index(v).present).dom().contains(va)
}

#[verifier::opaque]
pub open spec fn kernel_process_2m_mapping_changed(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, pt_ptr: RwLockPageTableRoot, va: VAddr) -> bool {
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& post.prc_mp.dom().contains(prc_ptr)
    &&& !pre.prc_mp.spec_index(prc_ptr).view().zombie
    &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
    &&& pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pt_ptr
    &&& post.prc_mp.spec_index(prc_ptr).view().pt_ptr == pt_ptr
    &&& pre.pt_mp.dom().contains(pt_ptr)
    &&& post.pt_mp.dom().contains(pt_ptr)
    &&& (whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr).mapping_2m().dom().contains(va) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr).mapping_2m().spec_index(va).present)
        != (whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr).mapping_2m().dom().contains(va) && whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr).mapping_2m().spec_index(va).present)
}

#[verifier::opaque]
pub open spec fn kernel_process_1g_mapping_changed(pre: &KernelK, post: &KernelK, prc_ptr: RwLockProcessPtr, pt_ptr: RwLockPageTableRoot, va: VAddr) -> bool {
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& post.prc_mp.dom().contains(prc_ptr)
    &&& !pre.prc_mp.spec_index(prc_ptr).view().zombie
    &&& !post.prc_mp.spec_index(prc_ptr).view().zombie
    &&& pre.prc_mp.spec_index(prc_ptr).view().pt_ptr == pt_ptr
    &&& post.prc_mp.spec_index(prc_ptr).view().pt_ptr == pt_ptr
    &&& pre.pt_mp.dom().contains(pt_ptr)
    &&& post.pt_mp.dom().contains(pt_ptr)
    &&& (whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr).mapping_1g().dom().contains(va) && whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr).mapping_1g().spec_index(va).present)
        != (whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr).mapping_1g().dom().contains(va) && whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr).mapping_1g().spec_index(va).present)
}

/// `share_4k_objects` read from the kernel objects it projects from.
#[verifier::opaque]
pub open spec fn share_4k_objects_k(krnl: KernelK, cpu_id: CpuId) -> Share4kObjects {
    let thrd_ptr = krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd->Some_0;
    let thread = krnl.thrd_mp.spec_index(thrd_ptr).view();
    match thread.syscall_progress.view()->Some_0->Share4k_origin {
        Share4kOrigin::NewProcess(record) => Share4kObjects {
            source_thrd: thrd_ptr, target: record.child->Some_0, quota_thrd: thrd_ptr, target_ctn: thread.owning_ctn, transfer_source: None,
        },
        Share4kOrigin::NewContainer(record) => Share4kObjects {
            source_thrd: thrd_ptr, target: krnl.ctn_mp.spec_index(record.child_ctn->Some_0).view().root_prc, quota_thrd: thrd_ptr,
            target_ctn: record.child_ctn->Some_0, transfer_source: Some(thread.owning_ctn),
        },
        Share4kOrigin::IpcPages { peer } => {
            let receiver = if krnl.thrd_mp.spec_index(peer).view().state->IPC_TRANSIT_wait is Receive { peer } else { thrd_ptr };
            Share4kObjects {
                source_thrd: if krnl.thrd_mp.spec_index(peer).view().state->IPC_TRANSIT_wait is Receive { thrd_ptr } else { peer },
                target: krnl.thrd_mp.spec_index(receiver).view().owning_prc, quota_thrd: receiver,
                target_ctn: krnl.thrd_mp.spec_index(receiver).view().owning_ctn, transfer_source: None,
            }
        },
        Share4kOrigin::ShareCaller4k => {
            let caller_thrd_ptr = thread.caller->Some_0;
            Share4kObjects {
                source_thrd: thrd_ptr, target: krnl.thrd_mp.spec_index(caller_thrd_ptr).view().owning_prc, quota_thrd: caller_thrd_ptr,
                target_ctn: thread.owning_ctn, transfer_source: None,
            }
        },
    }
}

/// `syscall_cpu_offline_request` and `syscall_cpu_offline_request_child` with every lock released again:
/// only the `target_cpu_id` request bit of the table of `ctn_ptr`, the caller's container or a direct child
/// of that live, non-zombie container, is set. On the child path (`held`) the cpu and the caller's container were
/// write-held by the cpu since `pre`, the container for the running process's depth, and are released.
#[verifier::opaque]
pub open spec fn kernel_cpu_offline_request_changed(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId, held: bool) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let caller = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let cpu_set_ptr = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set;
    let flags_ptr = cpu_offline_flags_ptr(ctn_ptr);
    &&& pre.inv()
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& if held { pre.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id) } else { pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None }
    &&& cpu.state is Running
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& pre.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& cpu.owning_ctn == ctn_ptr || (pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent == Some(cpu.owning_ctn)
        && (if held { caller.wlocked_by_thread(cpu_id) } else { caller.locking_thread() is None }) && !caller.being_killed() && !caller.view().zombie)
    &&& held ==> {
        &&& cpu.owning_ctn != ctn_ptr
        &&& cpu.current_prc is Some
        &&& pre.prc_mp.dom().contains(cpu.current_prc->Some_0)
        &&& caller.write_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
        &&& pre.cpu_op.view().view()[cpu_id as int] is InStep
    }
    &&& pre.cpu_set_mp.spec_index(cpu_set_ptr).locking_thread() is None
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& pre.cpu_arr.spec_index(target_cpu_id).value.view().view().owning_ctn == ctn_ptr
    &&& !(pre.cpu_arr.spec_index(target_cpu_id).value.view().view().state is Off)
    &&& !pre.cpu_offline_mp.spec_index(flags_ptr).flags.spec_index(target_cpu_id).view().view().requested
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, cpu_set_mp: post.cpu_set_mp, cpu_offline_mp: post.cpu_offline_mp, ctn_mp: post.ctn_mp, ..*pre })
    &&& post.cpu_op.view().view() == if held { pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(cpu.state)) } else { pre.cpu_op.view().view() }
    &&& post.cpu_arr.entries_unchanged_except(&pre.cpu_arr, cpu_id)
    &&& post.cpu_arr.spec_index(cpu_id).value.view().view() == pre.cpu_arr.spec_index(cpu_id).value.view().view()
    &&& post.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& post.cpu_arr.spec_index(cpu_id).value.killer_info() == pre.cpu_arr.spec_index(cpu_id).value.killer_info()
    &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, cpu.owning_ctn)
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).view() == caller.view()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).view_rodata() == caller.view_rodata()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).view_ghost() == caller.view_ghost()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).being_killed() == caller.being_killed()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).locking_thread() == if held { RwLockState::None } else { caller.locking_thread() }
    &&& post.cpu_set_mp.unchanged_except(&pre.cpu_set_mp, cpu_set_ptr)
    &&& post.cpu_set_mp.spec_index(cpu_set_ptr).locking_thread() is None
    &&& post.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() == pre.cpu_set_mp.spec_index(cpu_set_ptr).being_killed()
    &&& post.cpu_offline_mp.unchanged_except(&pre.cpu_offline_mp, flags_ptr)
    &&& cpu_offline_requests_of(post.cpu_offline_mp.spec_index(flags_ptr)) == cpu_offline_requests_of(pre.cpu_offline_mp.spec_index(flags_ptr)).update(target_cpu_id as int, true)
}

/// `syscall_cpu_online` and `syscall_cpu_online_child` with every lock released again: `target_cpu_id` left Off
/// for Idle and was reopened in the cpu set of `ctn_ptr`, the caller's container or a direct child of
/// that live, non-zombie container. On the child path (`held`) the cpu and the caller's container were write-held by
/// the cpu since `pre`, the container for the running process's depth, and are released.
#[verifier::opaque]
pub open spec fn kernel_cpu_online_changed(pre: &KernelK, post: &KernelK, cpu_id: CpuId, ctn_ptr: RwLockContainerPtr, target_cpu_id: CpuId, held: bool) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let caller = pre.ctn_mp.spec_index(cpu.owning_ctn);
    let target_cpu = pre.cpu_arr.spec_index(target_cpu_id).value.view().view();
    let cpu_set_ptr = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set;
    &&& pre.inv()
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& if held { pre.cpu_arr.spec_index(cpu_id).value.wlocked_by_thread(cpu_id) } else { pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None }
    &&& cpu.state is Running
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& pre.ctn_mp.dom().contains(cpu.owning_ctn)
    &&& cpu.owning_ctn == ctn_ptr || (pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent == Some(cpu.owning_ctn)
        && (if held { caller.wlocked_by_thread(cpu_id) } else { caller.locking_thread() is None }) && !caller.being_killed() && !caller.view().zombie)
    &&& held ==> {
        &&& cpu.owning_ctn != ctn_ptr
        &&& cpu.current_prc is Some
        &&& pre.prc_mp.dom().contains(cpu.current_prc->Some_0)
        &&& caller.write_owner_u() == Some(LockOwnerId::Some(pre.prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth))
        &&& pre.cpu_op.view().view()[cpu_id as int] is InStep
    }
    &&& pre.cpu_set_mp.spec_index(cpu_set_ptr).locking_thread() is None
    &&& index_valid(NUM_CPUS, target_cpu_id)
    &&& pre.cpu_arr.spec_index(target_cpu_id).value.locking_thread() is None
    &&& target_cpu.owning_ctn == ctn_ptr
    &&& target_cpu.state is Off
    &&& *post == (KernelK { cpu_arr: post.cpu_arr, cpu_op: post.cpu_op, cpu_set_mp: post.cpu_set_mp, ctn_mp: post.ctn_mp, ..*pre })
    &&& pre.cpu_op.view().view().len() == NUM_CPUS
    &&& post.cpu_op.view().view() == if held { pre.cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(cpu.state)).update(target_cpu_id as int, CpuOpState::Idle) }
        else { pre.cpu_op.view().view().update(target_cpu_id as int, CpuOpState::Idle) }
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id && i != target_cpu_id ==> post.cpu_arr.spec_index(i) == pre.cpu_arr.spec_index(i)
    &&& post.cpu_arr.spec_index(cpu_id).value.view().view() == pre.cpu_arr.spec_index(cpu_id).value.view().view()
    &&& post.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& post.cpu_arr.spec_index(cpu_id).value.killer_info() == pre.cpu_arr.spec_index(cpu_id).value.killer_info()
    &&& post.cpu_arr.spec_index(target_cpu_id).value.view().view() == (CpuView { state: CpuState::Idle, ..target_cpu })
    &&& post.cpu_arr.spec_index(target_cpu_id).value.locking_thread() is None
    &&& post.cpu_arr.spec_index(target_cpu_id).value.killer_info() == pre.cpu_arr.spec_index(target_cpu_id).value.killer_info()
    &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, cpu.owning_ctn)
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).view() == caller.view()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).view_rodata() == caller.view_rodata()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).view_ghost() == caller.view_ghost()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).being_killed() == caller.being_killed()
    &&& post.ctn_mp.spec_index(cpu.owning_ctn).locking_thread() == if held { RwLockState::None } else { caller.locking_thread() }
    &&& post.cpu_set_mp.unchanged_except(&pre.cpu_set_mp, cpu_set_ptr)
    &&& post.cpu_set_mp.spec_index(cpu_set_ptr).locking_thread() is None
    &&& post.cpu_set_mp.spec_index(cpu_set_ptr).being_killed() == pre.cpu_set_mp.spec_index(cpu_set_ptr).being_killed()
}

/// `cpu_id`'s TLB entries after it went Off: the default-PCID entry is flushed when `flushed_default_pcid`,
/// then every non-default PCID entry of the cpu is empty.
pub open spec fn cpu_tlb_after_cpu_went_off(tlb: Map<(CpuId, Pcid), SingleTLB>, cpu_id: CpuId, flushed_default_pcid: bool) -> Map<(CpuId, Pcid), SingleTLB> {
    let empty = SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() };
    let after_default = if flushed_default_pcid { tlb.insert((cpu_id, KERNEL_DEFAULT_PCID), empty) } else { tlb };
    Map::new(after_default.dom(), |key: (CpuId, Pcid)| if key.0 == cpu_id && key.1 != KERNEL_DEFAULT_PCID { empty } else { after_default.spec_index(key) })
}

#[verifier::opaque]
/// `cpu_offline_check` with every lock released again: the non-Off cpu `cpu_id`, with a pending request of
/// its container, went Off and unlocked, its live running thread (if any) was requeued at the tail of shard `cpu_id` with
/// the frame of its trap-frame slot, the request bit was cleared, and the cpu's TLB entries were flushed. The cpu may be write-held at `pre`; every
/// other cpu keeps its lock mode. The requeued thread's extended registers went to its save area and the cpu returned to the initial content.
pub open spec fn kernel_cpu_went_off_fields(pre: &KernelK, post: &KernelK, cpu_id: CpuId, flushed_default_pcid: bool) -> bool {
    let cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let previous = cpu.current_thrd;
    let ctn_ptr = cpu.owning_ctn;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().len() == NUM_CPUS
    &&& !(pre.cpu_op.view().view().spec_index(cpu_id as int) is User)
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, CpuOpState::Off)
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_fp.view().view() == if cpu.fp_on { pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state()) } else { pre.cpu_fp.view().view() }
    &&& forall|p: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(p)]
        pre.ctn_mp.dom().contains(p) ==> post.ctn_mp.spec_index(p).locking_thread() == pre.ctn_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)]
        pre.prc_mp.dom().contains(p) ==> post.prc_mp.spec_index(p).locking_thread() == pre.prc_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
        pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(p)]
        pre.edp_mp.dom().contains(p) ==> post.edp_mp.spec_index(p).locking_thread() == pre.edp_mp.spec_index(p).locking_thread()
    &&& forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
        pre.pt_mp.dom().contains(p) ==> {
            &&& post.pt_mp.spec_index(p).locking_thread() == pre.pt_mp.spec_index(p).locking_thread()
            &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pt_window_locks
        }
    &&& forall|p: RwLockPageTableRoot| #![trigger post.it_mp.spec_index(p)]
        pre.it_mp.dom().contains(p) ==> post.it_mp.spec_index(p).locking_thread() == pre.it_mp.spec_index(p).locking_thread()
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread()
    &&& post.cpu_set_mp.dom() == pre.cpu_set_mp.dom()
    &&& forall|p: RwLockCpuSetPtr| #![trigger post.cpu_set_mp.spec_index(p)]
        pre.cpu_set_mp.dom().contains(p) ==> post.cpu_set_mp.spec_index(p).locking_thread() == pre.cpu_set_mp.spec_index(p).locking_thread() && post.cpu_set_mp.spec_index(p).being_killed() == pre.cpu_set_mp.spec_index(p).being_killed()
    &&& kernel_pagetable_nonlock_fields_unchanged(pre.pt_mp, pre.pt_lower.view(), post.pt_mp, post.pt_lower.view())
    &&& kernel_iommu_table_nonlock_fields_unchanged(pre.it_mp, post.it_mp)
    &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
    &&& kernel_endpoint_nonlock_fields_unchanged(pre.edp_mp, post.edp_mp)
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.cpu_tlb.view() == cpu_tlb_after_cpu_went_off(pre.cpu_tlb.view(), cpu_id, flushed_default_pcid)
    &&& pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, KERNEL_DEFAULT_PCID)
    &&& post.cpu_arr.spec_index(cpu_id).value.locking_thread() is None
    &&& !(cpu.state is Off)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& pre.cpu_set_mp.spec_index(pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().cpu_set).locking_thread() is None
    &&& pre.cpu_offline_mp.dom().contains(cpu_offline_flags_ptr(ctn_ptr))
    &&& cpu_offline_requests_of(pre.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(ctn_ptr))).spec_index(cpu_id as int)
    &&& cpu.current_prc is Some == previous is Some
    &&& (previous is Some ==> {
        let prev = pre.thrd_mp.spec_index(previous->Some_0);
        let prc_ptr = cpu.current_prc->Some_0;
        &&& pre.thrd_mp.dom().contains(previous->Some_0)
        &&& prev.locking_thread() is None
        &&& !prev.being_killed()
        &&& prev.view().state == (ThreadState::RUNNING { cpu_id })
        &&& prev.view().owning_prc == prc_ptr
        &&& pre.prc_mp.dom().contains(prc_ptr)
        &&& pre.prc_mp.spec_index(prc_ptr).locking_thread() is None
        &&& !pre.prc_mp.spec_index(prc_ptr).being_killed()
    })
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
        index_valid(NUM_CPUS, i) ==> {
            let a = pre.cpu_arr.spec_index(i).value.view().view();
            let b = post.cpu_arr.spec_index(i).value.view().view();
            &&& b.owning_ctn == a.owning_ctn
            &&& b.state == if i == cpu_id { CpuState::Off } else { a.state }
            &&& b.current_prc == if i == cpu_id { None } else { a.current_prc }
            &&& b.current_thrd == if i == cpu_id { None } else { a.current_thrd }
            &&& b.current_pcid == if i == cpu_id { KERNEL_DEFAULT_PCID } else { a.current_pcid }
            &&& post.cpu_arr.spec_index(i).value.killer_info() == pre.cpu_arr.spec_index(i).value.killer_info()
        }
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let a_ro = a.view_rodata().view();
            let b_ro = b.view_rodata().view();
            &&& b.view().children.view() == a.view().children.view()
            &&& b.view().uppertree_seq.view() == a.view().uppertree_seq.view()
            &&& b.view_ghost().subtree_set.view() == a.view_ghost().subtree_set.view()
            &&& b.view().root_prc == a.view().root_prc
            &&& b.view().zombie == a.view().zombie
            &&& b.view_ghost().owned_prcs.view() == a.view_ghost().owned_prcs.view()
            &&& b.view_ghost().owned_thrds.view() == a.view_ghost().owned_thrds.view()
            &&& b.view_ghost().owned_edps.view() == a.view_ghost().owned_edps.view()
            &&& b.view().owned_pgs.view() == a.view().owned_pgs.view()
            &&& b_ro.parent == a_ro.parent
            &&& b_ro.depth == a_ro.depth
            &&& b_ro.sched_ptr == a_ro.sched_ptr
            &&& b_ro.cpu_set == a_ro.cpu_set
            &&& b.being_killed() == a.being_killed()
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)]
        pre.ctn_mp.dom().contains(c) ==> {
            let queue = scheduler_shards_of(pre.sched_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().sched_ptr));
            scheduler_shards_of(post.sched_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().sched_ptr)) == if c == ctn_ptr {
                match previous { Some(prev) => queue.update(cpu_id as int, queue.spec_index(cpu_id as int).push(prev)), None => queue }
            } else { queue }
        }
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view() == pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view()
    &&& forall|c: RwLockContainerPtr| #![trigger post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))]
        pre.ctn_mp.dom().contains(c) ==> cpu_offline_requests_of(post.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))) == if c == ctn_ptr {
            cpu_offline_requests_of(pre.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))).update(cpu_id as int, false)
        } else { cpu_offline_requests_of(pre.cpu_offline_mp.spec_index(cpu_offline_flags_ptr(c))) }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == if previous == Some(t) { ThreadState::SCHEDULED { cpu_id } } else { a.state }
            &&& b.caller == a.caller
            &&& b.callee == a.callee
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == a.last_cpu
            &&& b.quota_4k == a.quota_4k
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == a.edp_descriptors.view()
            &&& b.blocking_edp_ptr == a.blocking_edp_ptr
            &&& b.ipc_payload == a.ipc_payload
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == if previous == Some(t) { None } else { a.pending_ret }
            &&& (previous == Some(t) ==> b.trap_frame.view() == Some(pre.cpu_trap_frame.view().view().spec_index(cpu_id).value()))
            &&& (previous != Some(t) ==> b.trap_frame == a.trap_frame)
            &&& b.uses_fp == a.uses_fp
            &&& (previous == Some(t) && a.uses_fp ==> b.fp_area.view() == pre.cpu_fp.view().view().spec_index(cpu_id as int))
            &&& (!(previous == Some(t) && a.uses_fp) ==> b.fp_area == a.fp_area)
            &&& b.syscall_progress.view() == a.syscall_progress.view()
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// One staging-thread quota funds a new empty receive endpoint of `ctn_ptr` held only at descriptor
/// `edp_idx` of the staging thread, whose progress becomes `staging_progress`.
#[verifier::opaque]
pub open spec fn kernel_new_endpoint_fields(
    pre: &KernelK, post: &KernelK, ctn_ptr: RwLockContainerPtr, staging_thrd_ptr: RwLockThreadPtr, edp_idx: EndpointIdx,
    new_edp_ptr: RwLockEndpointPtr, staging_progress: Option<SyscallProgress>,
) -> bool {
    let new_endpoint = post.edp_mp.spec_index(new_edp_ptr);
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view()
    &&& post.cpu_fp.view().view() == pre.cpu_fp.view().view()
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.cpu_tlb.view() == pre.cpu_tlb.view()
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& pre.thrd_mp.dom().contains(staging_thrd_ptr)
    &&& !pre.edp_mp.dom().contains(new_edp_ptr)
    &&& edp_idx_valid(edp_idx)
    &&& pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k > 0
    &&& pre.thrd_mp.spec_index(staging_thrd_ptr).view().edp_descriptors.view().spec_index(edp_idx as int) is None
    &&& post.thrd_mp.spec_index(staging_thrd_ptr).view().edp_descriptors.view().spec_index(edp_idx as int) == Some(new_edp_ptr)
    &&& post.edp_mp.dom() == pre.edp_mp.dom().insert(new_edp_ptr)
    &&& forall|e: RwLockEndpointPtr| #![trigger post.edp_mp.spec_index(e)]
        pre.edp_mp.dom().contains(e) ==> {
            let a = pre.edp_mp.spec_index(e);
            let b = post.edp_mp.spec_index(e);
            &&& b.view().queue.view() == a.view().queue.view()
            &&& b.view().queue_state == a.view().queue_state
            &&& b.view().owning_thrds.view() == a.view().owning_thrds.view()
            &&& b.view().owning_ctn == a.view().owning_ctn
            &&& b.being_killed() == a.being_killed()
        }
    &&& new_endpoint.view().queue.view() == Seq::<RwLockThreadPtr>::empty()
    &&& new_endpoint.view().queue_state == EndpointState::RECEIVE
    &&& new_endpoint.view().owning_thrds.view() == set![(staging_thrd_ptr, edp_idx)]
    &&& new_endpoint.view().owning_ctn == ctn_ptr
    &&& !new_endpoint.being_killed()
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            &&& post.ctn_mp.spec_index(c).view() == pre.ctn_mp.spec_index(c).view()
            &&& post.ctn_mp.spec_index(c).view_rodata() == pre.ctn_mp.spec_index(c).view_rodata()
            &&& post.ctn_mp.spec_index(c).view_ghost() == if c == ctn_ptr {
                    ContainerGhost { owned_edps: Ghost(pre.ctn_mp.spec_index(c).view_ghost().owned_edps.view().insert(new_edp_ptr)), ..pre.ctn_mp.spec_index(c).view_ghost() }
                } else { pre.ctn_mp.spec_index(c).view_ghost() }
            &&& post.ctn_mp.spec_index(c).being_killed() == pre.ctn_mp.spec_index(c).being_killed()
        }
    &&& post.sched_mp == pre.sched_mp
    &&& post.pcid_allc_mp == pre.pcid_allc_mp
    &&& post.allc_4k_mp == pre.allc_4k_mp
    &&& post.allc_2m_mp == pre.allc_2m_mp
    &&& post.allc_1g_mp == pre.allc_1g_mp
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.pt_mp == pre.pt_mp
    &&& post.pt_lower == pre.pt_lower
    &&& post.it_mp == pre.it_mp
    &&& kernel_cpu_nonlock_fields_unchanged(pre.cpu_arr, post.cpu_arr)
    &&& kernel_process_nonlock_fields_unchanged(pre.prc_mp, post.prc_mp)
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)]
        pre.thrd_mp.dom().contains(t) ==> {
            let a = pre.thrd_mp.spec_index(t).view();
            let b = post.thrd_mp.spec_index(t).view();
            &&& b.state == a.state
            &&& b.caller == a.caller
            &&& b.callee == a.callee
            &&& b.owning_ctn == a.owning_ctn
            &&& b.owning_prc == a.owning_prc
            &&& b.last_cpu == a.last_cpu
            &&& b.quota_4k == if t == staging_thrd_ptr { a.quota_4k - 1 } else { a.quota_4k as int }
            &&& b.quota_2m == a.quota_2m
            &&& b.quota_1g == a.quota_1g
            &&& b.edp_descriptors.view() == if t == staging_thrd_ptr {
                    a.edp_descriptors.view().update(edp_idx as int, Some(new_edp_ptr))
                } else { a.edp_descriptors.view() }
            &&& b.blocking_edp_ptr == a.blocking_edp_ptr
            &&& b.ipc_payload == a.ipc_payload
            &&& b.pager_edp_idx == a.pager_edp_idx
            &&& b.pending_ret == a.pending_ret
            &&& b.trap_frame == a.trap_frame
            &&& b.uses_fp == a.uses_fp
            &&& b.fp_area == a.fp_area
            &&& b.syscall_progress.view() == if t == staging_thrd_ptr { staging_progress } else { a.syscall_progress.view() }
            &&& post.thrd_mp.spec_index(t).being_killed() == pre.thrd_mp.spec_index(t).being_killed()
        }
}

/// The running thread `thrd_ptr` exits from `cpu_id`, which goes idle. The thread leaves the thread map and its
/// container's thread set; its process drops it, absorbs its quota, and becomes a zombie without threads; a zombie
/// releases its PCID to its container; a zombie root process makes its container a zombie; the container owning the
/// thread's page regains one 4K quota; and at most the `(cpu_id, KERNEL_DEFAULT_PCID)` TLB entry is flushed. The cpu's extended
/// registers return to their initial content. The cpu's operation becomes Idle, or stays InStep while `cpu_held`: the cpu, still
/// write-held, has its own release step left.
#[verifier::opaque]
pub open spec fn kernel_thread_exit_fields(pre: &KernelK, post: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, flushed_default_pcid: bool, cpu_held: bool) -> bool {
    let thread = pre.thrd_mp.spec_index(thrd_ptr).view();
    let prc_ptr = thread.owning_prc;
    let ctn_ptr = thread.owning_ctn;
    let pre_process = pre.prc_mp.spec_index(prc_ptr);
    let post_process = post.prc_mp.spec_index(prc_ptr);
    let zombie = pre_process.view().owned_thrds.view().remove_value(thrd_ptr).len() == 0;
    let pre_cpu = pre.cpu_arr.spec_index(cpu_id).value.view().view();
    let post_cpu = post.cpu_arr.spec_index(cpu_id).value.view().view();
    let sole_holder = pre.pcid_counters_mp.spec_index(pcid_counters_ptr(pre.ctn_mp.spec_index(pre_process.view_rodata().view().owning_ctn).view_rodata().view().pcid_allc_ptr)).cells.spec_index(pre_process.view().pcid).view().view().count == 1;
    &&& index_valid(NUM_CPUS, cpu_id)
    &&& pre.cpu_op.view().view().len() == NUM_CPUS
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view().update(cpu_id as int, if cpu_held { CpuOpState::InStep } else { CpuOpState::Idle })
    &&& post.cpu_regs.view().view() == pre.cpu_regs.view().view()
    &&& post.cpu_trap_frame.view().view() == pre.cpu_trap_frame.view().view().remove(cpu_id)
    &&& post.cpu_fp.view().view() == if pre_cpu.fp_on { pre.cpu_fp.view().view().update(cpu_id as int, fp_init_state()) } else { pre.cpu_fp.view().view() }
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& !pre_process.view().zombie
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& post.irt.view().owners() == pre.irt.view().owners()
    &&& post.irt.view().iommu_roots() == pre.irt.view().iommu_roots()
    &&& post.iommu_tlb.view() == pre.iommu_tlb.view()
    &&& post.cpu_tlb.view() == if flushed_default_pcid {
        pre.cpu_tlb.view().insert((cpu_id, KERNEL_DEFAULT_PCID), SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
    } else { pre.cpu_tlb.view() }
    &&& pcid_needflush_bits_unchanged_except(post.pcid_needflush, pre.pcid_needflush, cpu_id, KERNEL_DEFAULT_PCID)
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& post.pt_mp == pre.pt_mp
    &&& post.pt_lower == pre.pt_lower
    &&& post.it_mp == pre.it_mp
    &&& post.edp_mp == pre.edp_mp
    &&& post.sched_mp == pre.sched_mp
    &&& forall|c: RwLockContainerPtr| #![trigger post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr)]
        pre.ctn_mp.dom().contains(c) ==> {
            let free = pre.pcid_allc_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view();
            post.pcid_allc_mp.spec_index(post.ctn_mp.spec_index(c).view_rodata().view().pcid_allc_ptr).view().free_stack.view()
                == if zombie && c == ctn_ptr && sole_holder {
                    free.push(pre_process.view_rodata().view().pcid)
                } else { free }
        }
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.allc_2m_mp == pre.allc_2m_mp
    &&& post.allc_1g_mp == pre.allc_1g_mp
    &&& forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) && i != cpu_id ==> post.cpu_arr.spec_index(i) == pre.cpu_arr.spec_index(i)
    &&& post_cpu.owning_ctn == pre_cpu.owning_ctn
    &&& post_cpu.state == CpuState::Idle
    &&& post_cpu.current_prc is None
    &&& post_cpu.current_pcid == KERNEL_DEFAULT_PCID
    &&& post_cpu.current_thrd is None
    &&& post.cpu_arr.spec_index(cpu_id).value.killer_info() == pre.cpu_arr.spec_index(cpu_id).value.killer_info()
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            let quota = pre.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int;
            &&& b.view() == if c == ctn_ptr { Container { zombie: a.view().zombie || (zombie && a.view().root_prc == prc_ptr), ..a.view() } } else { a.view() }
            &&& b.view_rodata() == a.view_rodata()
            &&& b.view_ghost().subtree_set == a.view_ghost().subtree_set
            &&& b.view_ghost().owned_prcs == a.view_ghost().owned_prcs
            &&& b.view_ghost().owned_edps == a.view_ghost().owned_edps
            &&& b.view_ghost().owned_thrds.view() == if c == ctn_ptr { a.view_ghost().owned_thrds.view().remove(thrd_ptr) } else { a.view_ghost().owned_thrds.view() }
            &&& b.being_killed() == a.being_killed()
            &&& post.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int == quota + if a.view().owned_pgs.view().contains(thrd_ptr) { 1int } else { 0int }
        }
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)] pre.prc_mp.dom().contains(p) && p != prc_ptr ==> post.prc_mp.spec_index(p) == pre.prc_mp.spec_index(p)
    &&& post_process.view() == (Process {
        zombie, state: post_process.view().state, quota_4k: (pre_process.view().quota_4k + thread.quota_4k) as usize, quota_2m: (pre_process.view().quota_2m + thread.quota_2m) as usize,
        quota_1g: (pre_process.view().quota_1g + thread.quota_1g) as usize, owned_thrds: post_process.view().owned_thrds, ..pre_process.view()
    })
    &&& post_process.view().owned_thrds.view() == pre_process.view().owned_thrds.view().remove_value(thrd_ptr)
    &&& post_process.view_rodata() == pre_process.view_rodata()
    &&& post_process.view_ghost() == pre_process.view_ghost()
    &&& post_process.being_killed() == pre_process.being_killed()
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom().remove(thrd_ptr)
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] post.thrd_mp.dom().contains(t) ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
}

/// Exit of a process's last thread returns the thread's and the process's whole `size` quota to their container's
/// allocator; besides that only the thread's progress changes.
#[verifier::opaque]
pub open spec fn kernel_thread_exit_quota_returned(pre: &KernelK, post: &KernelK, thrd_ptr: RwLockThreadPtr, size: PageSize) -> bool {
    let thread = pre.thrd_mp.spec_index(thrd_ptr);
    let prc_ptr = thread.view().owning_prc;
    let process = pre.prc_mp.spec_index(prc_ptr);
    let ctn_ptr = thread.view().owning_ctn;
    let progress = post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress;
    &&& pre.thrd_mp.dom().contains(thrd_ptr)
    &&& pre.prc_mp.dom().contains(prc_ptr)
    &&& pre.ctn_mp.dom().contains(ctn_ptr)
    &&& *post == (KernelK { cpu_op: post.cpu_op, prc_mp: post.prc_mp, thrd_mp: post.thrd_mp, allc_4k_mp: post.allc_4k_mp, allc_2m_mp: post.allc_2m_mp, allc_1g_mp: post.allc_1g_mp, ..*pre })
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom()
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] pre.thrd_mp.dom().contains(t) && t != thrd_ptr ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
    &&& post.thrd_mp.spec_index(thrd_ptr).view() == match size {
        PageSize::SZ4k => Thread { quota_4k: 0, syscall_progress: progress, ..thread.view() },
        PageSize::SZ2m => Thread { quota_2m: 0, syscall_progress: progress, ..thread.view() },
        PageSize::SZ1g => Thread { quota_1g: 0, syscall_progress: progress, ..thread.view() },
    }
    &&& post.thrd_mp.spec_index(thrd_ptr).locking_thread() == thread.locking_thread()
    &&& post.thrd_mp.spec_index(thrd_ptr).being_killed() == thread.being_killed()
    &&& post.prc_mp.dom() == pre.prc_mp.dom()
    &&& forall|p: RwLockProcessPtr| #![trigger post.prc_mp.spec_index(p)] pre.prc_mp.dom().contains(p) && p != prc_ptr ==> post.prc_mp.spec_index(p) == pre.prc_mp.spec_index(p)
    &&& post.prc_mp.spec_index(prc_ptr).view() == match size {
        PageSize::SZ4k => Process { quota_4k: 0, ..process.view() },
        PageSize::SZ2m => Process { quota_2m: 0, ..process.view() },
        PageSize::SZ1g => Process { quota_1g: 0, ..process.view() },
    }
    &&& post.prc_mp.spec_index(prc_ptr).view_rodata() == process.view_rodata()
    &&& post.prc_mp.spec_index(prc_ptr).view_ghost() == process.view_ghost()
    &&& post.prc_mp.spec_index(prc_ptr).locking_thread() == process.locking_thread()
    &&& post.prc_mp.spec_index(prc_ptr).being_killed() == process.being_killed()
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int
            == pre.allc_4k_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_4k).quota.view().view() as int + if c == ctn_ptr && size is SZ4k { process.view().quota_4k + thread.view().quota_4k } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int
            == pre.allc_2m_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_2m).quota.view().view() as int + if c == ctn_ptr && size is SZ2m { process.view().quota_2m + thread.view().quota_2m } else { 0 }
    &&& forall|c: RwLockContainerPtr| #![trigger post.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g)]
        pre.ctn_mp.dom().contains(c) ==> post.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int
            == pre.allc_1g_mp.spec_index(pre.ctn_mp.spec_index(c).view_rodata().view().allc_ptr_1g).quota.view().view() as int + if c == ctn_ptr && size is SZ1g { process.view().quota_1g + thread.view().quota_1g } else { 0 }
}

/// The killed dangling thread `dangling_thrd_ptr`, write-held and linked to no thread, leaves the thread map and its container's
/// thread set, and its page returns to its owning allocator. When the container of the killer's process `killer_prc_ptr` owns
/// the thread's page, that process gains one 4K quota; otherwise the 4K allocator of the container owning the page regains
/// one quota.
#[verifier::opaque]
pub open spec fn kernel_dangling_thread_reclaimed_fields(pre: &KernelK, post: &KernelK, dangling_thrd_ptr: RwLockThreadPtr, killer_prc_ptr: Option<RwLockProcessPtr>) -> bool {
    let to_killer_process = killer_prc_ptr is Some && pre.ctn_mp.spec_index(pre.prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(dangling_thrd_ptr);
    let dangling = pre.thrd_mp.spec_index(dangling_thrd_ptr);
    &&& pre.thrd_mp.dom().contains(dangling_thrd_ptr)
    &&& dangling.view().state is KILLED
    &&& dangling.locking_thread() is Write
    &&& dangling.view().caller is None
    &&& dangling.view().callee is None
    &&& *post == (KernelK { prc_mp: post.prc_mp, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..*pre })
    &&& killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr)
    &&& if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr->Some_0;
        let pre_process_lock = pre.prc_mp.spec_index(killer_prc_ptr);
        let post_process_lock = post.prc_mp.spec_index(killer_prc_ptr);
        &&& post.prc_mp.dom() == pre.prc_mp.dom()
        &&& post.prc_mp.unchanged_except(&pre.prc_mp, killer_prc_ptr)
        &&& post_process_lock.view() == (Process { quota_4k: (pre_process_lock.view().quota_4k + 1) as usize, ..pre_process_lock.view() })
        &&& pre_process_lock.view().quota_4k < usize::MAX
        &&& post_process_lock.view().quota_4k >= pre_process_lock.view().quota_4k
        &&& post_process_lock.view_lock() == pre_process_lock.view_lock()
        &&& post_process_lock.is_init() == pre_process_lock.is_init()
        &&& post_process_lock.control() == pre_process_lock.control()
        &&& post_process_lock.killer_info() == pre_process_lock.killer_info()
        &&& post_process_lock.view_rodata() == pre_process_lock.view_rodata()
        &&& post_process_lock.view_ghost() == pre_process_lock.view_ghost()
        &&& post_process_lock.locking_thread() == pre_process_lock.locking_thread()
        &&& post_process_lock.being_killed() == pre_process_lock.being_killed()
    } else { post.prc_mp == pre.prc_mp }
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            &&& b.view() == a.view()
            &&& b.view_rodata() == a.view_rodata()
            &&& b.view_ghost().subtree_set == a.view_ghost().subtree_set
            &&& b.view_ghost().owned_prcs == a.view_ghost().owned_prcs
            &&& b.view_ghost().owned_edps == a.view_ghost().owned_edps
            &&& b.view_ghost().owned_thrds.view() == if c == dangling.view().owning_ctn { a.view_ghost().owned_thrds.view().remove(dangling_thrd_ptr) } else { a.view_ghost().owned_thrds.view() }
            &&& b.locking_thread() == a.locking_thread()
            &&& b.being_killed() == a.being_killed()
            &&& b.control() == a.control()
            &&& post.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int
                == pre.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int + if a.view().owned_pgs.view().contains(dangling_thrd_ptr) && !to_killer_process { 1int } else { 0int }
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom().remove(dangling_thrd_ptr)
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] post.thrd_mp.dom().contains(t) ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
}

/// The dead caller `dangling_thrd_ptr` of the held thread `holder_thrd_ptr` was cut and freed in one section: the holder drops its
/// caller and call depth, the dead thread leaves the thread map and its containers' thread sets, its page goes to the 4K allocator of
/// the container owning it, whose quota grows by one, unless the killer's process `killer_prc_ptr` gains that quota.
pub open spec fn kernel_dead_caller_freed_fields(pre: &KernelK, post: &KernelK, holder_thrd_ptr: RwLockThreadPtr, dangling_thrd_ptr: RwLockThreadPtr, killer_prc_ptr: Option<RwLockProcessPtr>) -> bool {
    let to_killer_process = killer_prc_ptr is Some && pre.ctn_mp.spec_index(pre.prc_mp.spec_index(killer_prc_ptr->Some_0).view_rodata().view().owning_ctn).view().owned_pgs.view().contains(dangling_thrd_ptr);
    let dangling = pre.thrd_mp.spec_index(dangling_thrd_ptr);
    let holder = pre.thrd_mp.spec_index(holder_thrd_ptr);
    &&& pre.thrd_mp.dom().contains(dangling_thrd_ptr)
    &&& pre.thrd_mp.dom().contains(holder_thrd_ptr)
    &&& dangling.view().state is DANGLING
    &&& dangling.locking_thread() is Write
    &&& dangling.view().caller is None
    &&& dangling.view().callee == Some(holder_thrd_ptr)
    &&& holder.view().caller == Some(dangling_thrd_ptr)
    &&& *post == (KernelK { prc_mp: post.prc_mp, cpu_op: post.cpu_op, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pg_arr: post.pg_arr, allc_4k_mp: post.allc_4k_mp, ..*pre })
    &&& killer_prc_ptr matches Some(killer_prc_ptr) ==> pre.prc_mp.dom().contains(killer_prc_ptr)
    &&& if to_killer_process {
        let killer_prc_ptr = killer_prc_ptr->Some_0;
        let pre_process_lock = pre.prc_mp.spec_index(killer_prc_ptr);
        let post_process_lock = post.prc_mp.spec_index(killer_prc_ptr);
        &&& post.prc_mp.dom() == pre.prc_mp.dom()
        &&& post.prc_mp.unchanged_except(&pre.prc_mp, killer_prc_ptr)
        &&& post_process_lock.view() == (Process { quota_4k: (pre_process_lock.view().quota_4k + 1) as usize, ..pre_process_lock.view() })
        &&& pre_process_lock.view().quota_4k < usize::MAX
        &&& post_process_lock.view().quota_4k >= pre_process_lock.view().quota_4k
        &&& post_process_lock.view_lock() == pre_process_lock.view_lock()
        &&& post_process_lock.is_init() == pre_process_lock.is_init()
        &&& post_process_lock.control() == pre_process_lock.control()
        &&& post_process_lock.killer_info() == pre_process_lock.killer_info()
        &&& post_process_lock.view_rodata() == pre_process_lock.view_rodata()
        &&& post_process_lock.view_ghost() == pre_process_lock.view_ghost()
        &&& post_process_lock.locking_thread() == pre_process_lock.locking_thread()
        &&& post_process_lock.being_killed() == pre_process_lock.being_killed()
    } else { post.prc_mp == pre.prc_mp }
    &&& post.cpu_op.view().view() == pre.cpu_op.view().view()
    &&& post.ctn_mp.dom() == pre.ctn_mp.dom()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> {
            let a = pre.ctn_mp.spec_index(c);
            let b = post.ctn_mp.spec_index(c);
            &&& b.view() == a.view()
            &&& b.view_rodata() == a.view_rodata()
            &&& b.view_ghost().subtree_set == a.view_ghost().subtree_set
            &&& b.view_ghost().owned_prcs == a.view_ghost().owned_prcs
            &&& b.view_ghost().owned_edps == a.view_ghost().owned_edps
            &&& b.view_ghost().owned_thrds.view() == if c == dangling.view().owning_ctn { a.view_ghost().owned_thrds.view().remove(dangling_thrd_ptr) } else { a.view_ghost().owned_thrds.view() }
            &&& b.locking_thread() == a.locking_thread()
            &&& b.being_killed() == a.being_killed()
            &&& b.control() == a.control()
            &&& post.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int
                == pre.allc_4k_mp.spec_index(a.view_rodata().view().allc_ptr_4k).quota.view().view() as int + if a.view().owned_pgs.view().contains(dangling_thrd_ptr) && !to_killer_process { 1int } else { 0int }
        }
    &&& post.thrd_mp.dom() == pre.thrd_mp.dom().remove(dangling_thrd_ptr)
    &&& forall|t: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(t)] post.thrd_mp.dom().contains(t) && t != holder_thrd_ptr ==> post.thrd_mp.spec_index(t) == pre.thrd_mp.spec_index(t)
    &&& post.thrd_mp.spec_index(holder_thrd_ptr).view() == (Thread { caller: None, call_depth: Ghost(0), ..holder.view() })
    &&& post.thrd_mp.spec_index(holder_thrd_ptr).locking_thread() == holder.locking_thread()
    &&& post.thrd_mp.spec_index(holder_thrd_ptr).being_killed() == holder.being_killed()
    &&& post.thrd_mp.spec_index(holder_thrd_ptr).view_ghost() == holder.view_ghost()
}
/// `kernel_container2process_quota_{4k,2m,1g}_moved` at the page size `size`.
pub open spec fn kernel_container2process_quota_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_container2process_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ2m => kernel_container2process_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ1g => kernel_container2process_quota_1g_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
    }
}

/// `kernel_process2container_quota_{4k,2m,1g}_moved` at the page size `size`.
pub open spec fn kernel_process2container_quota_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_process2container_quota_4k_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ2m => kernel_process2container_quota_2m_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ1g => kernel_process2container_quota_1g_moved(pre, post, cpu_id, prc_ptr, ctn_ptr, delta),
    }
}

/// `kernel_process2thread_quota_{4k,2m,1g}_moved` at the page size `size`.
pub open spec fn kernel_process2thread_quota_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_process2thread_quota_4k_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ2m => kernel_process2thread_quota_2m_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ1g => kernel_process2thread_quota_1g_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
    }
}

/// `kernel_thread2process_quota_{4k,2m,1g}_moved` at the page size `size`.
pub open spec fn kernel_thread2process_quota_moved(pre: &KernelK, post: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_thread2process_quota_4k_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ2m => kernel_thread2process_quota_2m_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ1g => kernel_thread2process_quota_1g_moved(pre, post, cpu_id, prc_ptr, thrd_ptr, delta),
    }
}

/// `kernel_u_container2process_quota_{4k,2m,1g}_moved` at the page size `size`.
#[verifier::opaque]
pub open spec fn kernel_u_container2process_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_u_container2process_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ2m => kernel_u_container2process_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ1g => kernel_u_container2process_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
    }
}

/// `kernel_u_process2container_quota_{4k,2m,1g}_moved` at the page size `size`.
#[verifier::opaque]
pub open spec fn kernel_u_process2container_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, ctn_ptr: RwLockContainerPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_u_process2container_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ2m => kernel_u_process2container_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
        PageSize::SZ1g => kernel_u_process2container_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, ctn_ptr, delta),
    }
}

/// `kernel_u_process2thread_quota_{4k,2m,1g}_moved` at the page size `size`.
#[verifier::opaque]
pub open spec fn kernel_u_process2thread_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_u_process2thread_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ2m => kernel_u_process2thread_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ1g => kernel_u_process2thread_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
    }
}

/// `kernel_u_thread2process_quota_{4k,2m,1g}_moved` at the page size `size`.
#[verifier::opaque]
pub open spec fn kernel_u_thread2process_quota_moved(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, delta: int, size: PageSize) -> bool {
    match size {
        PageSize::SZ4k => kernel_u_thread2process_quota_4k_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ2m => kernel_u_thread2process_quota_2m_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
        PageSize::SZ1g => kernel_u_thread2process_quota_1g_moved(old_u, new_u, cpu_id, prc_ptr, thrd_ptr, delta),
    }
}

/// The `size` quota of the container `c` in the projection.
pub open spec fn container_u_quota(c: ContainerU, size: PageSize) -> usize {
    match size { PageSize::SZ4k => c.quota_4k, PageSize::SZ2m => c.quota_2m, PageSize::SZ1g => c.quota_1g }
}

/// The `size` quota of the process `p` in the projection.
pub open spec fn process_u_quota(p: ProcessU, size: PageSize) -> usize {
    match size { PageSize::SZ4k => p.quota_4k, PageSize::SZ2m => p.quota_2m, PageSize::SZ1g => p.quota_1g }
}

/// The `size` quota of the thread `t` in the projection.
pub open spec fn thread_u_quota(t: ThreadU, size: PageSize) -> usize {
    match size { PageSize::SZ4k => t.quota_4k, PageSize::SZ2m => t.quota_2m, PageSize::SZ1g => t.quota_1g }
}
} // verus!
