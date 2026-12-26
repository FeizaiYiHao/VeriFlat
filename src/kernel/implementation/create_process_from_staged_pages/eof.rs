use vstd::prelude::*;
use crate::*;
use super::*;

verus! {
/// Shared with `create_process_with_iommu_from_staged_pages` (`with_iommu`) and `create_process_sharing_pcid_from_staged_pages`;
/// without `with_iommu` the IOMMU page arguments are unused and passed as 0. The child joins the holders of `pcid`'s counter
/// cell, which is empty for a freshly reserved PCID and already counts the parent for a shared one.
#[verifier::opaque]
pub open spec fn create_process_from_staged_pages_eof_transition_framing(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, with_iommu: bool,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
) -> bool {
    let process_pg_idx = page_ptr2page_index(process_pg_ptr);
    let pagetable_pg_idx = page_ptr2page_index(pagetable_pg_ptr);
    let l4_pg_idx = page_ptr2page_index(l4_pg_ptr);
    let ancestors = pre.prc_mp.spec_index(parent_ptr).view().uppertree_seq.view().push(parent_ptr);
    let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
    let old_table = pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr);
    let new_table = post.pcid_counters_mp.spec_index(pcid_counters_table_ptr);
    let new_cell = new_table.cells.spec_index(pcid).view().view();
    &&& post.irt == pre.irt
    &&& post.cpu_arr == pre.cpu_arr
    &&& post.pcid_needflush == pre.pcid_needflush
    &&& post.cpu_hw_cr3_pcid == pre.cpu_hw_cr3_pcid
    &&& post.cpu_op == pre.cpu_op
    &&& post.cpu_regs == pre.cpu_regs
    &&& post.cpu_trap_frame == pre.cpu_trap_frame
    &&& post.cpu_fp == pre.cpu_fp
    &&& post.sched_mp == pre.sched_mp
    &&& post.cpu_set_mp == pre.cpu_set_mp
    &&& post.edp_mp == pre.edp_mp
    &&& post.allc_4k_mp == pre.allc_4k_mp
    &&& post.allc_2m_mp == pre.allc_2m_mp
    &&& post.allc_1g_mp == pre.allc_1g_mp
    &&& post.cpu_offline_mp == pre.cpu_offline_mp
    &&& post.pcid_counters_mp.dom() == pre.pcid_counters_mp.dom()
    &&& post.pcid_counters_mp.dom().contains(pcid_counters_table_ptr)
    &&& new_table.addr() == old_table.addr()
    &&& new_table.backing_allocator() == pcid_allc_ptr
    &&& old_table.backing_allocator() == pcid_allc_ptr
    &&& new_table.owning_ctn == old_table.owning_ctn
    &&& new_table.ctn_depth == old_table.ctn_depth
    &&& new_cell.count == old_table.cells.spec_index(pcid).view().view().count + 1
    &&& new_cell.holders.view() == old_table.cells.spec_index(pcid).view().view().holders.view().insert(process_pg_ptr)
    &&& forall|other: RwLockPcidCountersPtr|
        #![trigger post.pcid_counters_mp.spec_index(other)]
        #![trigger pre.pcid_counters_mp.spec_index(other)]
        other != pcid_counters_table_ptr && pre.pcid_counters_mp.dom().contains(other) ==> post.pcid_counters_mp.spec_index(other) == pre.pcid_counters_mp.spec_index(other)
    &&& forall|other: Pcid|
        #![trigger new_table.cells.spec_index(other)]
        #![trigger old_table.cells.spec_index(other)]
        other != pcid && pcid_valid(other) ==> new_table.cells.spec_index(other) == old_table.cells.spec_index(other)
    &&& forall|table: RwLockPcidCountersPtr, c: Pcid, p: RwLockProcessPtr|
        #![trigger post.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)]
        pre.pcid_counters_mp.dom().contains(table) && pcid_valid(c) && !(table == pcid_counters_table_ptr && c == pcid)
            ==> post.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p) == pre.pcid_counters_mp.spec_index(table).cells.spec_index(c).view().view().holders.view().contains(p)
    &&& post.cpu_tlb == pre.cpu_tlb
    &&& post.iommu_tlb == pre.iommu_tlb
    &&& post.rt_ctn == pre.rt_ctn
    &&& post.dflt_pt == pre.dflt_pt
    &&& post.pci_bars == pre.pci_bars
    &&& !with_iommu ==> forall|index: PageIndex|
        #![trigger post.pg_arr.spec_index(index)]
        #![trigger pre.pg_arr.spec_index(index)]
        index_valid(NUM_PAGES, index) && index != process_pg_idx && index != pagetable_pg_idx && index != l4_pg_idx ==> post.pg_arr.spec_index(index) == pre.pg_arr.spec_index(index)
    &&& with_iommu ==> forall|index: PageIndex|
        #![trigger post.pg_arr.spec_index(index)]
        #![trigger pre.pg_arr.spec_index(index)]
        index_valid(NUM_PAGES, index) && index != process_pg_idx && index != pagetable_pg_idx && index != l4_pg_idx
            && index != page_ptr2page_index(iommu_table_pg_ptr) && index != page_ptr2page_index(iommu_l4_pg_ptr) ==> post.pg_arr.spec_index(index) == pre.pg_arr.spec_index(index)
    &&& post.pg_arr.spec_index(l4_pg_idx).view().view() == (Page {
        state: PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: pagetable_pg_ptr, table_type: PT_TYPE } },
        perm_4k: post.pg_arr.spec_index(l4_pg_idx).view().view().perm_4k, ..pre.pg_arr.spec_index(l4_pg_idx).view().view()
    })
    &&& post.pg_arr.spec_index(l4_pg_idx).view().view().perm_4k.view().is_none()
    &&& post.pg_arr.spec_index(l4_pg_idx).view().view_rodata() == pre.pg_arr.spec_index(l4_pg_idx).view().view_rodata()
    &&& post.pg_arr.spec_index(l4_pg_idx).view().view_ghost() == pre.pg_arr.spec_index(l4_pg_idx).view().view_ghost()
    &&& post.pg_arr.spec_index(l4_pg_idx).view().locking_thread() == pre.pg_arr.spec_index(l4_pg_idx).view().locking_thread()
    &&& post.pg_arr.spec_index(pagetable_pg_idx).view().view() == (Page {
        state: PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: PT_TYPE } },
        perm_4k: post.pg_arr.spec_index(pagetable_pg_idx).view().view().perm_4k, ..pre.pg_arr.spec_index(pagetable_pg_idx).view().view()
    })
    &&& post.pg_arr.spec_index(pagetable_pg_idx).view().view().perm_4k.view().is_none()
    &&& post.pg_arr.spec_index(pagetable_pg_idx).view().view_rodata() == pre.pg_arr.spec_index(pagetable_pg_idx).view().view_rodata()
    &&& post.pg_arr.spec_index(pagetable_pg_idx).view().view_ghost() == pre.pg_arr.spec_index(pagetable_pg_idx).view().view_ghost()
    &&& post.pg_arr.spec_index(pagetable_pg_idx).view().locking_thread() == pre.pg_arr.spec_index(pagetable_pg_idx).view().locking_thread()
    &&& post.pg_arr.spec_index(process_pg_idx).view().view() == (Page {
        state: PageState::Allocated4k { state: Allocated4kPageState::AsProcess },
        perm_4k: post.pg_arr.spec_index(process_pg_idx).view().view().perm_4k, ..pre.pg_arr.spec_index(process_pg_idx).view().view()
    })
    &&& post.pg_arr.spec_index(process_pg_idx).view().view().perm_4k.view().is_none()
    &&& post.pg_arr.spec_index(process_pg_idx).view().view_rodata() == pre.pg_arr.spec_index(process_pg_idx).view().view_rodata()
    &&& post.pg_arr.spec_index(process_pg_idx).view().view_ghost() == pre.pg_arr.spec_index(process_pg_idx).view().view_ghost()
    &&& post.pg_arr.spec_index(process_pg_idx).view().locking_thread() == pre.pg_arr.spec_index(process_pg_idx).view().locking_thread()
    &&& post.pt_mp.dom() == pre.pt_mp.dom().insert(pagetable_pg_ptr)
    &&& forall|pt_ptr: RwLockPageTableRoot|
        #![trigger post.pt_mp.dom().contains(pt_ptr)]
        #![trigger post.pt_mp.spec_index(pt_ptr)]
        #![trigger pre.pt_mp.spec_index(pt_ptr)]
        post.pt_mp.dom().contains(pt_ptr) && pt_ptr != pagetable_pg_ptr ==> {
            &&& pre.pt_mp.dom().contains(pt_ptr)
            &&& post.pt_mp.spec_index(pt_ptr) == pre.pt_mp.spec_index(pt_ptr)
        }
    // Field-level table->process framing: the pre-state trigger term of process_pagetable_wf's table->process conjunct.
    &&& forall|pt_ptr: RwLockPageTableRoot|
        #![trigger post.pt_mp.spec_index(pt_ptr).view().higher.prc_ptr]
        post.pt_mp.dom().contains(pt_ptr) && pt_ptr != pagetable_pg_ptr ==> post.pt_mp.spec_index(pt_ptr).view().higher.prc_ptr == pre.pt_mp.spec_index(pt_ptr).view().higher.prc_ptr
    &&& forall|pt_ptr: RwLockPageTableRoot|
        #![trigger post.pt_mp.view().spec_index(pt_ptr).is_init()]
        post.pt_mp.dom().contains(pt_ptr) && pt_ptr != pagetable_pg_ptr ==> {
            &&& post.pt_mp.view().spec_index(pt_ptr).is_init()
            &&& post.pt_mp.view().spec_index(pt_ptr).addr() == pt_ptr
        }
    &&& post.pt_mp.view().spec_index(pagetable_pg_ptr).is_init()
    &&& post.pt_mp.view().spec_index(pagetable_pg_ptr).addr() == pagetable_pg_ptr
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).is_init()
    &&& !post.pt_mp.spec_index(pagetable_pg_ptr).being_killed()
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.prc_ptr == process_pg_ptr
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.pcid_value() == pcid
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.cr3 == l4_pg_ptr
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.kernel_l4_end == pre.dflt_pt.view().kernel_l4_end
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.table_stale_cpus.view() == Set::<CpuId>::empty()
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.pci.view() == Map::<PciBdf, Set<PciBarMapping>>::empty()
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_pg_ptr, post.pt_lower.view().spec_index(pagetable_pg_ptr))
    &&& post.pt_mp.spec_index(pagetable_pg_ptr).view().lower_backup.view() == post.pt_lower.view().spec_index(pagetable_pg_ptr)
    &&& forall|pt_ptr: RwLockPageTableRoot|
        #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr)]
        pre.pt_mp.dom().contains(pt_ptr) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pt_ptr) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt_ptr)
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_pg_ptr).wf()
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_pg_ptr).is_empty()
    &&& whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_pg_ptr).page_closure() =~= set![l4_pg_ptr]
    &&& post.prc_mp.dom() == pre.prc_mp.dom().insert(process_pg_ptr)
    &&& forall|p_ptr: RwLockProcessPtr|
        #![trigger post.prc_mp.dom().contains(p_ptr)]
        #![trigger post.prc_mp.spec_index(p_ptr)]
        post.prc_mp.dom().contains(p_ptr) && p_ptr != process_pg_ptr ==> {
            &&& pre.prc_mp.dom().contains(p_ptr)
            &&& post.prc_mp.spec_index(p_ptr).is_init() == pre.prc_mp.spec_index(p_ptr).is_init()
            &&& post.prc_mp.spec_index(p_ptr).locking_thread() == pre.prc_mp.spec_index(p_ptr).locking_thread()
            &&& post.prc_mp.spec_index(p_ptr).being_killed() == pre.prc_mp.spec_index(p_ptr).being_killed()
            &&& post.prc_mp.spec_index(p_ptr).killer_info() == pre.prc_mp.spec_index(p_ptr).killer_info()
            &&& post.prc_mp.spec_index(p_ptr).view_rodata() == pre.prc_mp.spec_index(p_ptr).view_rodata()
            &&& post.prc_mp.spec_index(p_ptr).view().uppertree_seq == pre.prc_mp.spec_index(p_ptr).view().uppertree_seq
            &&& post.prc_mp.spec_index(p_ptr).view() == if p_ptr == parent_ptr {
                Process { children: post.prc_mp.spec_index(p_ptr).view().children, ..pre.prc_mp.spec_index(p_ptr).view() }
            } else {
                pre.prc_mp.spec_index(p_ptr).view()
            }
        }
    &&& forall|p_ptr: RwLockProcessPtr|
        #![trigger post.prc_mp.spec_index(process_pg_ptr).view().uppertree_seq.view().to_set().contains(p_ptr)]
        #![trigger post.prc_mp.spec_index(p_ptr).view_ghost().subtree_set]
        post.prc_mp.spec_index(process_pg_ptr).view().uppertree_seq.view().to_set().contains(p_ptr)
            ==> post.prc_mp.spec_index(p_ptr).view_ghost().subtree_set.view() == pre.prc_mp.spec_index(p_ptr).view_ghost().subtree_set.view().insert(process_pg_ptr)
    &&& forall|p_ptr: RwLockProcessPtr|
        #![trigger post.prc_mp.spec_index(p_ptr).view_ghost().subtree_set]
        pre.prc_mp.dom().contains(p_ptr) && !post.prc_mp.spec_index(process_pg_ptr).view().uppertree_seq.view().to_set().contains(p_ptr)
            ==> post.prc_mp.spec_index(p_ptr).view_ghost().subtree_set == pre.prc_mp.spec_index(p_ptr).view_ghost().subtree_set
    &&& forall|p_ptr: RwLockProcessPtr|
        #![trigger post.prc_mp.view().spec_index(p_ptr).is_init()]
        post.prc_mp.dom().contains(p_ptr) && p_ptr != process_pg_ptr ==> {
            &&& post.prc_mp.view().spec_index(p_ptr).is_init()
            &&& post.prc_mp.view().spec_index(p_ptr).addr() == p_ptr
        }
    &&& post.prc_mp.view().spec_index(process_pg_ptr).is_init()
    &&& post.prc_mp.view().spec_index(process_pg_ptr).addr() == process_pg_ptr
    &&& post.prc_mp.spec_index(parent_ptr).view().children.view() == pre.prc_mp.spec_index(parent_ptr).view().children.view().push(process_pg_ptr)
    &&& !pre.prc_mp.spec_index(parent_ptr).view().children.map().dom().contains(post.prc_mp.spec_index(process_pg_ptr).view().parent_linkedlist_node.addr())
    &&& post.prc_mp.spec_index(parent_ptr).view().children.map() == pre.prc_mp.spec_index(parent_ptr).view().children.map().insert(post.prc_mp.spec_index(process_pg_ptr).view().parent_linkedlist_node.addr(), process_pg_ptr)
    &&& post.prc_mp.spec_index(process_pg_ptr).is_init()
    &&& !post.prc_mp.spec_index(process_pg_ptr).being_killed()
    &&& post.prc_mp.spec_index(process_pg_ptr).wlocked()
    &&& !post.prc_mp.spec_index(process_pg_ptr).view().zombie
    &&& post.prc_mp.spec_index(process_pg_ptr).view().state.view() is Creating
    &&& post.prc_mp.spec_index(process_pg_ptr).view().pcid == pcid
    &&& post.prc_mp.spec_index(process_pg_ptr).view().pt_ptr == pagetable_pg_ptr
    &&& post.prc_mp.spec_index(process_pg_ptr).view().quota_4k == 0
    &&& post.prc_mp.spec_index(process_pg_ptr).view().quota_2m == 0
    &&& post.prc_mp.spec_index(process_pg_ptr).view().quota_1g == 0
    &&& !post.prc_mp.spec_index(process_pg_ptr).view().parent_linkedlist_node.is_init()
    &&& post.prc_mp.spec_index(process_pg_ptr).view().parent_linkedlist_node.addr() == process_parent_node_addr(process_pg_ptr)
    &&& post.prc_mp.spec_index(process_pg_ptr).view().children.view() == Seq::<RwLockProcessPtr>::empty()
    &&& post.prc_mp.spec_index(process_pg_ptr).view().owned_thrds.view() == Seq::<RwLockThreadPtr>::empty()
    &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().owning_ctn == ctn_ptr
    &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().ctn_depth == pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth
    &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().parent == Some(parent_ptr)
    &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().depth == pre.prc_mp.spec_index(parent_ptr).view_rodata().view().depth + 1
    &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().pt_ptr == pagetable_pg_ptr
    &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().cr3 == l4_pg_ptr
    &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().pcid == pcid
    &&& post.prc_mp.spec_index(process_pg_ptr).view().uppertree_seq.view() == ancestors
    &&& post.prc_mp.spec_index(process_pg_ptr).view_ghost().subtree_set.view() == Set::<RwLockProcessPtr>::empty()
    &&& post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr)
    &&& post.ctn_mp.spec_index(ctn_ptr).view() == pre.ctn_mp.spec_index(ctn_ptr).view()
    &&& post.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view() == pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().insert(process_pg_ptr)
    &&& post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata()
    &&& post.ctn_mp.spec_index(ctn_ptr).view_ghost() == (ContainerGhost { owned_prcs: post.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs, ..pre.ctn_mp.spec_index(ctn_ptr).view_ghost() })
    &&& post.ctn_mp.spec_index(ctn_ptr).locking_thread() == pre.ctn_mp.spec_index(ctn_ptr).locking_thread()
    &&& post.ctn_mp.spec_index(ctn_ptr).control() == pre.ctn_mp.spec_index(ctn_ptr).control()
    &&& forall|c: RwLockContainerPtr| #![trigger post.ctn_mp.spec_index(c)]
        pre.ctn_mp.dom().contains(c) ==> post.ctn_mp.spec_index(c).view_ghost().owned_thrds == pre.ctn_mp.spec_index(c).view_ghost().owned_thrds
    &&& forall|c_ptr: RwLockContainerPtr|
        #![trigger post.ctn_mp.view().spec_index(c_ptr).is_init()]
        pre.ctn_mp.dom().contains(c_ptr) ==> {
            &&& post.ctn_mp.view().spec_index(c_ptr).is_init() == pre.ctn_mp.view().spec_index(c_ptr).is_init()
            &&& post.ctn_mp.view().spec_index(c_ptr).addr() == pre.ctn_mp.view().spec_index(c_ptr).addr()
        }
    &&& post.thrd_mp.unchanged_except(&pre.thrd_mp, staging_thrd_ptr)
    &&& post.thrd_mp.spec_index(staging_thrd_ptr).view() == (Thread {
        quota_4k: post.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k,
        temp_allc_cache_4k: post.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k, reserved_pcid: Ghost(None), ..pre.thrd_mp.spec_index(staging_thrd_ptr).view()
    })
    &&& post.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view().is_empty()
    &&& post.thrd_mp.spec_index(staging_thrd_ptr).locking_thread() == pre.thrd_mp.spec_index(staging_thrd_ptr).locking_thread()
    &&& post.thrd_mp.spec_index(staging_thrd_ptr).being_killed() == pre.thrd_mp.spec_index(staging_thrd_ptr).being_killed()
    &&& post.thrd_mp.spec_index(staging_thrd_ptr).killer_info() == pre.thrd_mp.spec_index(staging_thrd_ptr).killer_info()
    &&& post.thrd_mp.spec_index(staging_thrd_ptr).view_ghost() == pre.thrd_mp.spec_index(staging_thrd_ptr).view_ghost()
    &&& forall|t_ptr: RwLockThreadPtr|
        #![trigger post.thrd_mp.view().spec_index(t_ptr).is_init()]
        pre.thrd_mp.dom().contains(t_ptr) ==> {
            &&& post.thrd_mp.view().spec_index(t_ptr).is_init() == pre.thrd_mp.view().spec_index(t_ptr).is_init()
            &&& post.thrd_mp.view().spec_index(t_ptr).addr() == pre.thrd_mp.view().spec_index(t_ptr).addr()
        }
    &&& post.pcid_allc_mp == pre.pcid_allc_mp
    &&& with_iommu ==> {
        let iommu_table_pg_idx = page_ptr2page_index(iommu_table_pg_ptr);
        let iommu_l4_pg_idx = page_ptr2page_index(iommu_l4_pg_ptr);
        &&& post.pg_arr.spec_index(iommu_l4_pg_idx).view().view() == (Page {
            state: PageState::Allocated4k { state: Allocated4kPageState::PageTable { pt_root: iommu_table_pg_ptr, table_type: IOMMU_TYPE } },
            perm_4k: post.pg_arr.spec_index(iommu_l4_pg_idx).view().view().perm_4k, ..pre.pg_arr.spec_index(iommu_l4_pg_idx).view().view()
        })
        &&& post.pg_arr.spec_index(iommu_l4_pg_idx).view().view().perm_4k.view().is_none()
        &&& post.pg_arr.spec_index(iommu_l4_pg_idx).view().view_rodata() == pre.pg_arr.spec_index(iommu_l4_pg_idx).view().view_rodata()
        &&& post.pg_arr.spec_index(iommu_l4_pg_idx).view().view_ghost() == pre.pg_arr.spec_index(iommu_l4_pg_idx).view().view_ghost()
        &&& post.pg_arr.spec_index(iommu_l4_pg_idx).view().locking_thread() == pre.pg_arr.spec_index(iommu_l4_pg_idx).view().locking_thread()
        &&& post.pg_arr.spec_index(iommu_table_pg_idx).view().view() == (Page {
            state: PageState::Allocated4k { state: Allocated4kPageState::AsPageTableRoot { table_type: IOMMU_TYPE } },
            perm_4k: post.pg_arr.spec_index(iommu_table_pg_idx).view().view().perm_4k, ..pre.pg_arr.spec_index(iommu_table_pg_idx).view().view()
        })
        &&& post.pg_arr.spec_index(iommu_table_pg_idx).view().view().perm_4k.view().is_none()
        &&& post.pg_arr.spec_index(iommu_table_pg_idx).view().view_rodata() == pre.pg_arr.spec_index(iommu_table_pg_idx).view().view_rodata()
        &&& post.pg_arr.spec_index(iommu_table_pg_idx).view().view_ghost() == pre.pg_arr.spec_index(iommu_table_pg_idx).view().view_ghost()
        &&& post.pg_arr.spec_index(iommu_table_pg_idx).view().locking_thread() == pre.pg_arr.spec_index(iommu_table_pg_idx).view().locking_thread()
        &&& post.it_mp.dom() == pre.it_mp.dom().insert(iommu_table_pg_ptr)
        &&& forall|it_ptr: RwLockPageTableRoot|
            #![trigger post.it_mp.dom().contains(it_ptr)]
            #![trigger post.it_mp.spec_index(it_ptr)]
            #![trigger pre.it_mp.spec_index(it_ptr)]
            post.it_mp.dom().contains(it_ptr) && it_ptr != iommu_table_pg_ptr ==> {
                &&& pre.it_mp.dom().contains(it_ptr)
                &&& post.it_mp.spec_index(it_ptr) == pre.it_mp.spec_index(it_ptr)
            }
        &&& forall|it_ptr: RwLockPageTableRoot|
            #![trigger post.it_mp.view().spec_index(it_ptr).is_init()]
            post.it_mp.dom().contains(it_ptr) && it_ptr != iommu_table_pg_ptr ==> {
                &&& post.it_mp.view().spec_index(it_ptr).is_init()
                &&& post.it_mp.view().spec_index(it_ptr).addr() == it_ptr
            }
        &&& post.it_mp.view().spec_index(iommu_table_pg_ptr).is_init()
        &&& post.it_mp.view().spec_index(iommu_table_pg_ptr).addr() == iommu_table_pg_ptr
        &&& post.it_mp.spec_index(iommu_table_pg_ptr).is_init()
        &&& !post.it_mp.spec_index(iommu_table_pg_ptr).being_killed()
        &&& post.it_mp.spec_index(iommu_table_pg_ptr).view().prc_ptr == process_pg_ptr
        &&& post.it_mp.spec_index(iommu_table_pg_ptr).view().did is None
        &&& post.it_mp.spec_index(iommu_table_pg_ptr).view().cr3 == iommu_l4_pg_ptr
        &&& post.it_mp.spec_index(iommu_table_pg_ptr).view().is_empty()
        &&& post.it_mp.spec_index(iommu_table_pg_ptr).view().page_closure() == set![iommu_l4_pg_ptr]
        &&& post.it_mp.spec_index(iommu_table_pg_ptr).locking_thread() is Write
        &&& post.prc_mp.spec_index(process_pg_ptr).view().it_ptr == Some(iommu_table_pg_ptr)
        &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().iommu_cr3 == Some(iommu_l4_pg_ptr)
        &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().it_ptr == Some(iommu_table_pg_ptr)
        &&& post.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k == pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k - 5
    }
    &&& !with_iommu ==> {
        &&& post.it_mp == pre.it_mp
        &&& post.prc_mp.spec_index(process_pg_ptr).view().it_ptr is None
        &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().iommu_cr3 is None
        &&& post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().it_ptr is None
        &&& post.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k == pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k - 3
    }
}

/// The new table is empty: no user L4 entry is non-empty, so no L3 entry is non-empty and no window is locked.
proof fn create_process_from_staged_pages_eof_new_table_empty(post: KernelK, pagetable_pg_ptr: PagePtr)
    requires
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_pg_ptr).wf(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_pg_ptr).is_empty(),
    ensures
        forall|r: RwLockPageTableRoot, l4i: L4Index| #![trigger post.pt_mp.spec_index(r).view().higher.spec_nonempty_l4(l4i)]
            r == pagetable_pg_ptr && post.pt_mp.spec_index(r).view().higher.kernel_l4_end <= l4i && pei_valid(l4i) ==> post.pt_mp.spec_index(r).view().higher.spec_nonempty_l4(l4i) is None,
        forall|r: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index| #![trigger post.pt_mp.spec_index(r).view().higher.spec_nonempty_l3(l4i, l3i)]
            r == pagetable_pg_ptr && post.pt_mp.spec_index(r).view().higher.kernel_l4_end <= l4i && pei_valid(l4i) && pei_valid(l3i)
                ==> post.pt_mp.spec_index(r).view().higher.spec_nonempty_l3(l4i, l3i) is None,
        forall|r: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, thread_id: LockThreadId|
            #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), r).window_locked_by_thread(l4i, l3i, l2i, thread_id)]
            r == pagetable_pg_ptr && whole_pagetable(post.pt_mp, post.pt_lower.view(), r).kernel_l4_end() <= l4i && pei_valid(l4i)
                ==> !whole_pagetable(post.pt_mp, post.pt_lower.view(), r).window_locked_by_thread(l4i, l3i, l2i, thread_id),
{ reveal(PageTableHigher::wf_l4); }

pub(crate) proof fn create_process_from_staged_pages_eof_subsystems_inv(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().inv(),
        post.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().inv(),
        post.pt_mp.perms_wf(),
        post.pt_mp.spec_index(pagetable_pg_ptr).inv(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(process_pg_ptr).inv(),
        post.prc_mp.spec_index(parent_ptr).inv(),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.spec_index(ctn_ptr).inv(),
        post.thrd_mp.spec_index(staging_thrd_ptr).inv(),
        thread_objects_wf(post.thrd_mp),
        pcid_counters_objects_wf(post.pcid_counters_mp),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
    ensures
        post.subsystems_inv(),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    let process_pg_idx = page_ptr2page_index(process_pg_ptr);
    let pagetable_pg_idx = page_ptr2page_index(pagetable_pg_ptr);
    let l4_pg_idx = page_ptr2page_index(l4_pg_ptr);
    assert(process_pg_idx != pagetable_pg_idx && process_pg_idx != l4_pg_idx && pagetable_pg_idx != l4_pg_idx) by {
        page_ptr2page_index_neq(process_pg_ptr, pagetable_pg_ptr); page_ptr2page_index_neq(process_pg_ptr, l4_pg_ptr);
    };
    assert(pagetable_objects_wf(post.pt_mp)) by { reveal(pagetable_objects_wf); };
    assert(pagetable_lower_wf(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_lower_wf); };
    assert(pagetable_window_holders_hold_pagetable(post.pt_mp, post.pt_lower.view())) by {
        create_process_from_staged_pages_eof_new_table_empty(post, pagetable_pg_ptr);
        reveal(pagetable_window_holders_hold_pagetable); reveal(WholePageTable::wf_window_locks);
    };
    assert(pagetable_hidden_leaves_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_hidden_leaves_only_when_locked); };
    assert(pagetable_hidden_l1_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_hidden_l1_only_when_locked); };
    assert(pagetable_window_stale_cpus_only_when_locked(post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_window_stale_cpus_only_when_locked); };
    assert(pagetable_table_stale_cpus_only_when_wlocked(post.pt_mp)) by { reveal(pagetable_table_stale_cpus_only_when_wlocked); };
    assert(page_array_wf(post.pg_arr)) by { reveal(page_array_wf); };
    assert(process_tree_fields_wf(post.prc_mp)) by {
        assert(process_tree_fields_wf(pre.prc_mp)) by { reveal(process_objects_wf); };
        reveal(container_process_wf);
        assert(!pre.prc_mp.spec_index(parent_ptr).view().children.view().contains(process_pg_ptr)) by {
            reveal(container_process_tree_wf); reveal(process_children_parent_wf);
        };
        assert(!pre.prc_mp.spec_index(parent_ptr).view().uppertree_seq.view().contains(parent_ptr)) by {
            reveal(container_process_tree_wf); reveal(process_uppertree_seq_wf); reveal(process_subtree_set_wf); process_objects_wf_at(pre.prc_mp, parent_ptr);
        };
        process_objects_wf_at(pre.prc_mp, parent_ptr);
    };
    assert(process_objects_wf(post.prc_mp)) by { reveal(process_objects_wf); };
    assert(container_objects_wf(post.ctn_mp)) by {
        container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, parent_ptr); container_objects_wf_at(pre.ctn_mp, ctn_ptr);
        reveal(container_objects_wf); reveal(container_tree_fields_wf);
    };
    assert(pcid_allocator_objects_wf(post.pcid_allc_mp)) by { reveal(pcid_allocator_objects_wf); };
}

/// The new page table and its root page close `mapped_4k_page_pagetable_wf`.
proof fn create_process_from_staged_pages_eof_mapped_4k_page_pagetable(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        forall|pt: RwLockPageTableRoot|
            #![trigger post.pt_mp.dom().contains(pt)]
            post.pt_mp.dom().contains(pt) ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
                #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i)]
                pt != pagetable_pg_ptr ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).spec_nonempty_4k_l1(l4i, l3i, l2i, l1i),
    ensures
        mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    hide(Seq::contains);
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(mapped_4k_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        broadcast use whole_pagetable_is_empty_implies_no_nonempty_4k; reveal(mapped_4k_page_pagetable_wf); reveal(pagetable_lower_wf); page_ptr_valid_implies_page_index_valid();
    };
}

/// The new page table and its root page close `mapped_2m_page_pagetable_wf`.
proof fn create_process_from_staged_pages_eof_mapped_2m_page_pagetable(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        forall|pt: RwLockPageTableRoot|
            #![trigger post.pt_mp.dom().contains(pt)]
            post.pt_mp.dom().contains(pt) ==> forall|l4i: L4Index, l3i: L3Index, l2i: L2Index|
                #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).spec_nonempty_2m_l2(l4i, l3i, l2i)]
                pt != pagetable_pg_ptr ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), pt).spec_nonempty_2m_l2(l4i, l3i, l2i) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pt).spec_nonempty_2m_l2(l4i, l3i, l2i),
    ensures
        mapped_2m_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    hide(Seq::contains);
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(mapped_2m_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        broadcast use whole_pagetable_is_empty_implies_no_nonempty_2m; reveal(mapped_2m_page_pagetable_wf); reveal(pagetable_lower_wf); page_ptr_valid_implies_page_index_valid();
    };
}

/// The new page table and its root page close `mapped_1g_page_pagetable_wf`.
proof fn create_process_from_staged_pages_eof_mapped_1g_page_pagetable(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        mapped_1g_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
{
    hide(Seq::contains);
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(mapped_1g_page_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by {
        broadcast use whole_pagetable_is_empty_implies_no_nonempty_1g; reveal(mapped_1g_page_pagetable_wf); reveal(pagetable_objects_wf); page_ptr_valid_implies_page_index_valid();
    };
}

proof fn create_process_from_staged_pages_eof_page_table_relations(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp),
{
    create_process_from_staged_pages_eof_page_mapping_relations(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_table_pages(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_process_tables(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
}

/// The new process's empty page table maps no page: every page keeps its page-table and IOMMU mappings and their owners.
proof fn create_process_from_staged_pages_eof_page_mapping_relations(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        page_mappings_pagetable_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr),
        page_mappings_iommu_table_wf(post.it_mp, post.pg_arr),
        container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    create_process_from_staged_pages_eof_mapped_4k_page_pagetable(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_mapped_2m_page_pagetable(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_mapped_1g_page_pagetable(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    assert(container_process_page_pagetable_wf(post.ctn_mp, post.prc_mp, post.pt_mp, post.pg_arr)) by { reveal(container_process_page_pagetable_wf); };
    assert(page_mappings_iommu_table_wf(post.it_mp, post.pg_arr) && container_process_page_iommu_table_wf(post.ctn_mp, post.prc_mp, post.it_mp, post.pg_arr)) by { reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf); reveal(iommu_table_objects_wf); page_ptr_valid_implies_page_index_valid(); };
}

/// The page-table and IOMMU-table page records stay well formed with the new process's table pages.
proof fn create_process_from_staged_pages_eof_table_pages(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr),
        iommu_table_pages_wf(post.it_mp, post.pg_arr),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(pagetable_pages_wf(post.pt_mp, post.pt_lower.view(), post.pg_arr)) by { reveal(pagetable_pages_wf); };
    assert(iommu_table_pages_wf(post.it_mp, post.pg_arr)) by { iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); };
}

/// The new process owns its new empty page table and no IOMMU table; every other process keeps its tables.
proof fn create_process_from_staged_pages_eof_process_tables(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        process_pagetable_wf(post.prc_mp, post.pt_mp),
        process_iommu_table_wf(post.prc_mp, post.it_mp),
        process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr),
        pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(process_pagetable_wf(post.prc_mp, post.pt_mp)) by { reveal(process_pagetable_wf); };
    assert(process_iommu_table_wf(post.prc_mp, post.it_mp)) by { reveal(process_iommu_table_wf); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by {
        reveal(process_emptied_tables_wf);
    };
    assert(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied(post.pt_mp, post.prc_mp)) by {
        create_process_from_staged_pages_eof_new_table_empty(post, pagetable_pg_ptr);
        reveal(pagetable_hidden_l4_l3_entries_only_when_wlocked_or_emptied);
    };
}

broadcast proof fn create_process_from_staged_pages_eof_thread_staged_pages_4k_backward(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
    thrd_ptr: RwLockThreadPtr, pg_ptr: PagePtr,
)
    requires
        thread_staged_4k_pages_wf(pre.thrd_mp, pre.pg_arr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        post.thrd_mp.dom().contains(thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr),
    ensures
        #![trigger create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
            post.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k.view().contains(pg_ptr)]
        page_ptr_valid(pg_ptr) && post.pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr }),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    if thrd_ptr != staging_thrd_ptr {
        thread_staged_4k_pages_wf_at(pre.thrd_mp, pre.pg_arr, thrd_ptr, pg_ptr);
        thread_staged_4k_pages_wf_at(pre.thrd_mp, pre.pg_arr, staging_thrd_ptr, process_pg_ptr);
        thread_staged_4k_pages_wf_at(pre.thrd_mp, pre.pg_arr, staging_thrd_ptr, pagetable_pg_ptr);
        thread_staged_4k_pages_wf_at(pre.thrd_mp, pre.pg_arr, staging_thrd_ptr, l4_pg_ptr);
        page_ptr_valid_implies_page_index_valid();
    }
}

proof fn create_process_from_staged_pages_eof_memory_relations(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr),
        container_owned_pages_wf(post.ctn_mp, post.pg_arr),
        hugepage_2m_wf(post.pg_arr),
        hugepage_1g_wf(post.pg_arr),
        container_pages_wf(post.ctn_mp, post.pg_arr),
        process_pages_wf(post.prc_mp, post.pg_arr),
        thread_pages_wf(post.thrd_mp, post.pg_arr),
        scheduler_pages_wf(post.sched_mp, post.pg_arr),
        cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr),
        pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr),
        thread_staged_pages_wf(post.thrd_mp, post.pg_arr),
        endpoint_pages_wf(post.edp_mp, post.pg_arr),
        allocator_free_page_ptrs_wf(post.allc_4k_mp),
        allocator_free_page_ptrs_wf(post.allc_2m_mp),
        allocator_free_page_ptrs_wf(post.allc_1g_mp),
        container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
        allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr),
        allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr),
        allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(allocator_pages_wf(post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp, post.pg_arr)) by {
        allocator_4k_pages_wf_preserved_for_page_state_eq(pre.allc_4k_mp, post.allc_4k_mp, pre.pg_arr, post.pg_arr);
        allocator_2m_pages_wf_preserved_for_page_state_eq(pre.allc_2m_mp, post.allc_2m_mp, pre.pg_arr, post.pg_arr);
        allocator_1g_pages_wf_preserved_for_page_state_eq(pre.allc_1g_mp, post.allc_1g_mp, pre.pg_arr, post.pg_arr);
    };
    assert(container_owned_pages_wf(post.ctn_mp, post.pg_arr)) by { container_page_owner_wf_preserved_for_owned_pages_and_owning_container_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(hugepage_2m_wf(post.pg_arr)) by { hugepage_2m_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(hugepage_1g_wf(post.pg_arr)) by { hugepage_1g_wf_preserved_for_page_state_eq(pre.pg_arr, post.pg_arr); };
    assert(container_pages_wf(post.ctn_mp, post.pg_arr)) by { container_pages_wf_preserved_for_page_state_eq(pre.ctn_mp, post.ctn_mp, pre.pg_arr, post.pg_arr); };
    assert(process_pages_wf(post.prc_mp, post.pg_arr)) by { reveal(process_pages_wf); };
    assert(thread_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_pages_wf_preserved_for_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(scheduler_pages_wf(post.sched_mp, post.pg_arr)) by { scheduler_pages_wf_preserved_for_page_state_eq(pre.sched_mp, post.sched_mp, pre.pg_arr, post.pg_arr); };
    assert(cpu_set_pages_wf(post.cpu_set_mp, post.pg_arr)) by { reveal(cpu_set_pages_wf); };
    assert(pcid_allocator_pages_wf(post.pcid_allc_mp, post.pg_arr)) by { pcid_allocator_pages_wf_preserved_for_page_state_eq(pre.pcid_allc_mp, post.pcid_allc_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_4k_pages_wf(post.thrd_mp, post.pg_arr)) by { broadcast use create_process_from_staged_pages_eof_thread_staged_pages_4k_backward; reveal(thread_staged_4k_pages_wf); };
    assert(thread_staged_2m_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_2m_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(thread_staged_1g_pages_wf(post.thrd_mp, post.pg_arr)) by { thread_staged_1g_pages_wf_preserved_for_temp_cache_and_owned_page_state_eq(pre.thrd_mp, post.thrd_mp, pre.pg_arr, post.pg_arr); };
    assert(endpoint_pages_wf(post.edp_mp, post.pg_arr)) by { endpoint_pages_wf_preserved_for_page_state_eq(pre.edp_mp, post.edp_mp, pre.pg_arr, post.pg_arr); };
    assert(container_allocator_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { container_allocator_wf_preserved_for_owner_eq(pre.ctn_mp, post.ctn_mp, pre.allc_4k_mp, post.allc_4k_mp, pre.allc_2m_mp, post.allc_2m_mp, pre.allc_1g_mp, post.allc_1g_mp); };
    assert(allocator_4k_free_lists_wf(post.allc_4k_mp, post.pg_arr)) by {
        reveal(allocator_4k_free_lists_wf); reveal(allocator_global_pool_4k_pages_wf); reveal(allocator_cpu_cache_4k_pages_wf);
        reveal(allocator_free_page_ptrs_wf);
    };
    assert(allocator_2m_free_lists_wf(post.allc_2m_mp, post.pg_arr)) by {
        reveal(allocator_2m_free_lists_wf); reveal(allocator_global_pool_2m_pages_wf); reveal(allocator_cpu_cache_2m_pages_wf);
        reveal(allocator_free_page_ptrs_wf);
    };
    assert(allocator_1g_free_lists_wf(post.allc_1g_mp, post.pg_arr)) by {
        reveal(allocator_1g_free_lists_wf); reveal(allocator_global_pool_1g_pages_wf); reveal(allocator_cpu_cache_1g_pages_wf);
        reveal(allocator_free_page_ptrs_wf);
    };
}

pub(crate) proof fn create_process_from_staged_pages_eof_allocator_quota_wf(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, with_iommu: bool,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        with_iommu ==> {
            &&& process_pg_ptr != iommu_table_pg_ptr && process_pg_ptr != iommu_l4_pg_ptr
            &&& pagetable_pg_ptr != iommu_table_pg_ptr && pagetable_pg_ptr != iommu_l4_pg_ptr
            &&& l4_pg_ptr != iommu_table_pg_ptr && l4_pg_ptr != iommu_l4_pg_ptr
            &&& iommu_table_pg_ptr != iommu_l4_pg_ptr
        },
        !pre.prc_mp.dom().contains(process_pg_ptr),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k >= if with_iommu { 5usize } else { 3usize },
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= if with_iommu {
            set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, iommu_table_pg_ptr, iommu_l4_pg_ptr]
        } else {
            set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr]
        },
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, with_iommu, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_4k_mp),
        container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_2m_mp),
        container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, post.thrd_mp, post.allc_1g_mp),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    assert(container_allocator_quota_sum_4k_wf(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.allc_4k_mp)) by {
        let old_target_owned = pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
        reveal(container_process_wf); zero_member_insert_implies_process_effective_quota_fold_sums_unchanged(old_target_owned, pre.prc_mp, post.prc_mp, process_pg_ptr);
        unchanged_members_implies_process_effective_quota_4k_fold_sum_eq_forall(); reveal(container_allocator_quota_sum_4k_wf);
    };
    assert(container_thread_wf(post.ctn_mp, pre.thrd_mp)) by { reveal(container_thread_wf); };
    container_allocator_quota_sum_4k_wf_preserved_for_thread_4k_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_4k_mp);
    assert(container_allocator_quota_sum_2m_wf(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.allc_2m_mp)) by {
        let old_target_owned = pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
        reveal(container_process_wf); zero_member_insert_implies_process_effective_quota_fold_sums_unchanged(old_target_owned, pre.prc_mp, post.prc_mp, process_pg_ptr);
        unchanged_members_implies_process_effective_quota_2m_fold_sum_eq_forall(); reveal(container_allocator_quota_sum_2m_wf);
    };
    container_allocator_quota_sum_2m_wf_preserved_for_thread_2m_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_2m_mp);
    assert(container_allocator_quota_sum_1g_wf(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.allc_1g_mp)) by {
        let old_target_owned = pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
        reveal(container_process_wf); zero_member_insert_implies_process_effective_quota_fold_sums_unchanged(old_target_owned, pre.prc_mp, post.prc_mp, process_pg_ptr);
        unchanged_members_implies_process_effective_quota_1g_fold_sum_eq_forall(); reveal(container_allocator_quota_sum_1g_wf);
    };
    container_allocator_quota_sum_1g_wf_preserved_for_thread_1g_fields(post.ctn_mp, post.prc_mp, pre.thrd_mp, post.thrd_mp, post.allc_1g_mp);
}

pub(crate) proof fn create_process_from_staged_pages_eof_memory_management_inv(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        post.subsystems_inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k >= 3,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        post.memory_management_inv(),
{
    create_process_from_staged_pages_eof_page_table_relations(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_memory_relations(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_allocator_quota_wf(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_process_kernel_pages_owner_wf(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_page_object_owner_wf(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_container_kill_retire_wf(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    assert(allocator_1g_cpu_caches_empty_wf(post.allc_1g_mp)) by { reveal(create_process_from_staged_pages_eof_transition_framing); };
    assert(pci_bar_table_wf(post.pci_bars.view())) by { reveal(create_process_from_staged_pages_eof_transition_framing); };
    assert(pci_bar_pages_unavailable_wf(post.pci_bars.view(), post.pg_arr)) by {
        reveal(create_process_from_staged_pages_eof_transition_framing); reveal(pci_bar_pages_unavailable_wf);
    };
    create_process_from_staged_pages_eof_pagetable_pci_mappings_wf(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
}

/// `pagetable_pci_mappings_wf`: the BAR table and every existing page table and IOMMU table are unchanged, and the new tables are empty.
pub(crate) proof fn create_process_from_staged_pages_eof_pagetable_pci_mappings_wf(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, with_iommu: bool,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, with_iommu, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view()),
{
    broadcast use whole_pagetable_is_empty_implies_no_nonempty_4k, whole_pagetable_is_empty_implies_no_nonempty_2m, whole_pagetable_is_empty_implies_no_nonempty_1g;
    reveal(create_process_from_staged_pages_eof_transition_framing);
    reveal(pagetable_pci_mappings_wf);
}

/// The staged pages leave their thread for kernel-object states that name no owner object, so every page keeps its
/// object owner.
pub(crate) proof fn create_process_from_staged_pages_eof_page_object_owner_wf(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, with_iommu: bool,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, with_iommu, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr),
{
    reveal(create_process_from_staged_pages_eof_transition_framing); reveal(page_object_owner_wf); reveal(container_owned_pages_wf);
    broadcast use thread_staged_pages_wf_page_at;
}

/// The new process's container owns its parent, so it is not retire-ready; every other container and the allocators are
/// unchanged.
pub(crate) proof fn create_process_from_staged_pages_eof_container_kill_retire_wf(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, with_iommu: bool,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        container_kill_retire_wf(pre.ctn_mp, pre.allc_4k_mp, pre.allc_2m_mp, pre.allc_1g_mp),
        container_process_wf(pre.ctn_mp, pre.prc_mp),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, with_iommu, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp),
{ reveal(create_process_from_staged_pages_eof_transition_framing); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, parent_ptr); reveal(container_kill_retire_wf); }

/// The new process's object page, page-table root page, and L4 page belong to its container; every other page keeps its
/// state, owner, and process.
proof fn create_process_from_staged_pages_eof_process_kernel_pages_owner_wf(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
    ensures
        process_object_pages_owner_wf(post.prc_mp, post.pt_mp, post.it_mp, post.pg_arr),
{
    hide(Seq::contains); reveal(create_process_from_staged_pages_eof_transition_framing);
    page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
    reveal(process_object_pages_owner_wf); reveal(process_pages_wf); reveal(pagetable_pages_wf); reveal(iommu_table_pages_wf); reveal(process_pagetable_wf); reveal(process_iommu_table_wf);
}

pub(crate) proof fn create_process_from_staged_pages_eof_process_tree_invariants(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, with_iommu: bool,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        !pre.prc_mp.dom().contains(process_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().depth < usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, with_iommu, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        post.prc_mp.spec_index(process_pg_ptr).inv(),
        post.prc_mp.spec_index(parent_ptr).inv(),
        post.ctn_mp.spec_index(ctn_ptr).inv(),
        post.thrd_mp.spec_index(staging_thrd_ptr).inv(),
        post.pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
        process_objects_wf(post.prc_mp),
    ensures
        container_tree_wf(post.rt_ctn, post.ctn_mp),
        container_process_wf(post.ctn_mp, post.prc_mp),
        container_process_tree_wf(post.ctn_mp, post.prc_mp),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    let ancestors = pre.prc_mp.spec_index(parent_ptr).view().uppertree_seq.view().push(parent_ptr);
    let root_process = pre.ctn_mp.spec_index(ctn_ptr).view().root_prc;
    let process_tree_dom = pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view();
    assert(process_tree_wf(root_process, process_tree_dom, pre.prc_mp)) by { reveal(container_process_wf); reveal(container_process_tree_wf); };
    assert(process_add_child_ensures(root_process, process_tree_dom, pre.prc_mp, post.prc_mp, parent_ptr, process_pg_ptr)) by { reveal(container_process_wf); ancestors.to_set_ensures(); seq_push_implies_contains::<RwLockProcessPtr>(); };
    process_add_child_ensures_implies_process_tree_wf(root_process, process_tree_dom, pre.prc_mp, post.prc_mp, parent_ptr, process_pg_ptr);
    assert(container_tree_wf(post.rt_ctn, post.ctn_mp)) by { container_no_change_to_tree_fields_implies_wf(pre.rt_ctn, pre.ctn_mp, post.ctn_mp); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); reveal(container_objects_wf); };
    assert(container_process_tree_wf(post.ctn_mp, post.prc_mp)) by {
        reveal(container_process_tree_wf); reveal(container_process_wf); reveal(process_uppertree_seq_wf); process_no_change_to_tree_fields_implies_wf_forall();
        ancestors.to_set_ensures();
    };
}

pub(crate) proof fn create_process_from_staged_pages_eof_process_management_inv(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, with_iommu: bool,
    iommu_table_pg_ptr: PagePtr, iommu_l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr, staging_thrd_ptr: RwLockThreadPtr,
    ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        !pre.prc_mp.dom().contains(process_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().depth < usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().reserved_pcid.view() == Some(pcid),
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, with_iommu, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        post.prc_mp.spec_index(process_pg_ptr).inv(),
        post.prc_mp.spec_index(parent_ptr).inv(),
        post.ctn_mp.spec_index(ctn_ptr).inv(),
        post.thrd_mp.spec_index(staging_thrd_ptr).inv(),
        post.pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
        post.subsystems_inv(),
    ensures
        post.process_management_inv(),
{
    hide(Seq::contains); reveal(create_process_from_staged_pages_eof_transition_framing);
    create_process_from_staged_pages_eof_process_tree_invariants(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, with_iommu, iommu_table_pg_ptr, iommu_l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    assert(post.process_management_inv()) by {
        assert(container_endpoint_wf(post.ctn_mp, post.edp_mp)) by { container_endpoint_wf_preserved_for_endpoint_owner_eq(pre.ctn_mp, post.ctn_mp, pre.edp_mp, post.edp_mp); };
        assert(container_cpu_wf(post.ctn_mp, post.cpu_set_mp, post.cpu_arr)) by {
            reveal(create_process_from_staged_pages_eof_transition_framing); reveal(container_cpu_wf);
        };
        assert(thread_endpoint_descriptors_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_descriptors_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_endpoint_queue_wf(post.thrd_mp, post.edp_mp)) by { thread_endpoint_queue_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.edp_mp); };
        assert(thread_caller_callee_wf(post.thrd_mp)) by { thread_caller_callee_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp); };
        assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
        assert(container_thread_endpoint_wf(post.ctn_mp, post.thrd_mp, post.edp_mp)) by {
            container_thread_endpoint_wf_preserved_for_descriptor_owner_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, pre.edp_mp, post.edp_mp);
            reveal(container_endpoint_wf);
            reveal(thread_endpoint_descriptors_wf);
        };
        assert(container_scheduler_wf(post.ctn_mp, post.sched_mp)) by { container_scheduler_wf_preserved_for_scheduler_owner_eq(pre.ctn_mp, post.ctn_mp, pre.sched_mp, post.sched_mp); };
        assert(container_cpu_set_wf(post.ctn_mp, post.cpu_set_mp)) by { reveal(container_cpu_set_wf); };
        assert(container_cpu_offline_flags_wf(post.ctn_mp, post.cpu_offline_mp)) by { container_cpu_offline_flags_wf_preserved_for_flags_owner_eq(pre.ctn_mp, post.ctn_mp, pre.cpu_offline_mp, post.cpu_offline_mp); };
        assert(container_pcid_allocator_wf(post.ctn_mp, post.pcid_allc_mp)) by { reveal(container_pcid_allocator_wf); };
        assert(pcid_allocator_pcid_counters_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by { reveal(pcid_allocator_pcid_counters_wf); };
        thread_pcid_counter_reservation_wf_thread_at(pre.ctn_mp, pre.thrd_mp, pre.pcid_allc_mp, pre.pcid_counters_mp, staging_thrd_ptr);
        let pcid_counters_table_ptr = pcid_counters_ptr(pcid_allc_ptr);
        let old_cell = pre.pcid_counters_mp.spec_index(pcid_counters_table_ptr).cells.spec_index(pcid).view().view();
        assert(old_cell.count == 0 && old_cell.holders.view() =~= Set::empty()) by { pcid_counters_objects_wf_at(pre.pcid_counters_mp, pcid_counters_table_ptr); broadcast use vstd::set::lemma_set_contains_len; };
        assert(pcid_free_stack_wf(post.pcid_allc_mp, post.pcid_counters_mp)) by {
            pcid_free_stack_wf_at(pre.pcid_allc_mp, pre.pcid_counters_mp, pcid_allc_ptr, pcid);
            reveal(pcid_free_stack_wf);
            reveal(pcid_allocator_pcid_counters_wf);
        };
        assert(process_pcid_counter_wf(post.ctn_mp, post.prc_mp, post.pcid_counters_mp)) by {
            pcid_allocator_pcid_counters_wf_at(pre.pcid_allc_mp, pre.pcid_counters_mp, pcid_allc_ptr);
            reveal(process_pcid_counter_wf); reveal(container_pcid_allocator_wf); reveal(process_objects_wf);
        };
        assert(thread_pcid_counter_reservation_wf(post.ctn_mp, post.thrd_mp, post.pcid_allc_mp, post.pcid_counters_mp)) by {
            reveal(thread_pcid_counter_reservation_wf); reveal(pcid_allocator_reservations_wf);
            reveal(container_pcid_allocator_wf);
            reveal(pcid_allocator_pcid_counters_wf);
        };
        assert(thread_scheduler_wf(post.ctn_mp, post.thrd_mp, post.sched_mp)) by {
            thread_scheduler_wf_preserved_for_scheduled_thread_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp, post.sched_mp);
            reveal(container_thread_wf);
        };
        assert(container_thread_wf(post.ctn_mp, post.thrd_mp)) by { container_thread_wf_preserved_for_container_thread_link_eq(pre.ctn_mp, post.ctn_mp, pre.thrd_mp, post.thrd_mp); };
        assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
        assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { container_kill_mark_wf_at(pre.ctn_mp, pre.prc_mp, ctn_ptr); reveal(container_kill_mark_wf); reveal(LockedMap::spec_index); };
        assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); container_process_wf_process_at(pre.ctn_mp, pre.prc_mp, parent_ptr); };
        assert(process_state_lock_wf(post.prc_mp)) by { reveal(process_state_lock_wf); };
        assert(process_cpu_wf(post.prc_mp, post.cpu_arr)) by { reveal(process_cpu_wf); };
        assert(process_thread_wf(post.prc_mp, post.thrd_mp)) by { reveal(Seq::contains); reveal(process_thread_wf); };
        assert(process_emptied_threads_wf(post.prc_mp, post.thrd_mp)) by { reveal(process_emptied_threads_wf); };
        assert(thread_cpu_wf(post.thrd_mp, post.cpu_arr)) by { thread_cpu_wf_preserved_for_thread_process_management_fields(pre.thrd_mp, post.thrd_mp, post.cpu_arr); };
    };
}

pub(super) proof fn create_process_from_staged_pages_eof_inv(
    pre: KernelK, post: KernelK, process_pg_ptr: PagePtr, pagetable_pg_ptr: PagePtr, l4_pg_ptr: PagePtr, parent_ptr: RwLockProcessPtr,
    staging_thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, pcid_allc_ptr: RwLockPcidAllocatorPtr, pcid: Pcid,
)
    requires
        pre.inv(),
        page_ptr_valid(process_pg_ptr),
        page_ptr_valid(pagetable_pg_ptr),
        page_ptr_valid(l4_pg_ptr),
        process_pg_ptr != pagetable_pg_ptr,
        process_pg_ptr != l4_pg_ptr,
        pagetable_pg_ptr != l4_pg_ptr,
        !pre.prc_mp.dom().contains(process_pg_ptr),
        !pre.pt_mp.dom().contains(pagetable_pg_ptr),
        pre.prc_mp.dom().contains(parent_ptr),
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        pre.prc_mp.spec_index(parent_ptr).view_rodata().view().depth < usize::MAX,
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.thrd_mp.dom().contains(staging_thrd_ptr),
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().owning_ctn == ctn_ptr,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k >= 3,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().temp_allc_cache_4k.view() =~= set![process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr],
        pre.pcid_allc_mp.dom().contains(pcid_allc_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().pcid_allc_ptr == pcid_allc_ptr,
        pre.thrd_mp.spec_index(staging_thrd_ptr).view().reserved_pcid.view() == Some(pcid),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().state == (PageState::Owned4k { thrd_ptr: staging_thrd_ptr }),
        pre.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().view().owning_ctn == ctn_ptr,
        create_process_from_staged_pages_eof_transition_framing(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid),
        post.pg_arr.inv(),
        post.pg_arr.spec_index(page_ptr2page_index(process_pg_ptr)).view().inv(),
        post.pg_arr.spec_index(page_ptr2page_index(pagetable_pg_ptr)).view().inv(),
        post.pg_arr.spec_index(page_ptr2page_index(l4_pg_ptr)).view().inv(),
        post.pt_mp.perms_wf(),
        post.pt_mp.spec_index(pagetable_pg_ptr).inv(),
        post.prc_mp.perms_wf(),
        post.prc_mp.spec_index(process_pg_ptr).inv(),
        post.prc_mp.spec_index(parent_ptr).inv(),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.spec_index(ctn_ptr).inv(),
        post.thrd_mp.spec_index(staging_thrd_ptr).inv(),
        thread_objects_wf(post.thrd_mp),
        pcid_counters_objects_wf(post.pcid_counters_mp),
        post.pcid_allc_mp.perms_wf(),
        post.pcid_allc_mp.spec_index(pcid_allc_ptr).inv(),
    ensures
        post == (KernelK { pg_arr: post.pg_arr, prc_mp: post.prc_mp, pt_mp: post.pt_mp, pt_lower: post.pt_lower, ctn_mp: post.ctn_mp, thrd_mp: post.thrd_mp, pcid_counters_mp: post.pcid_counters_mp, ..pre }),
        post.prc_mp.dom() == pre.prc_mp.dom().insert(process_pg_ptr),
        post.prc_mp.spec_index(parent_ptr).view().owned_thrds == pre.prc_mp.spec_index(parent_ptr).view().owned_thrds,
        post.prc_mp.spec_index(parent_ptr).being_killed() == pre.prc_mp.spec_index(parent_ptr).being_killed(),
        !post.prc_mp.spec_index(process_pg_ptr).being_killed(),
        !post.prc_mp.spec_index(process_pg_ptr).view().zombie,
        post.prc_mp.spec_index(process_pg_ptr).view().state.view() is Creating,
        post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().owning_ctn == ctn_ptr,
        post.prc_mp.spec_index(process_pg_ptr).view_rodata().view().pt_ptr == pagetable_pg_ptr,
        post.prc_mp.spec_index(process_pg_ptr).view().it_ptr == None,
        post.pt_mp.dom() == pre.pt_mp.dom().insert(pagetable_pg_ptr),
        forall|pt: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(pt)]
            pre.pt_mp.dom().contains(pt) ==> post.pt_mp.spec_index(pt) == pre.pt_mp.spec_index(pt),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_pg_ptr).is_empty(),
        post.pt_mp.spec_index(pagetable_pg_ptr).view().higher.prc_ptr == process_pg_ptr,
        post.prc_mp.spec_index(process_pg_ptr).view().pt_ptr == pagetable_pg_ptr,
        post.ctn_mp.dom() == pre.ctn_mp.dom(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).being_killed() == pre.ctn_mp.spec_index(ctn_ptr).being_killed(),
        post.ctn_mp.spec_index(ctn_ptr).killer_info() == pre.ctn_mp.spec_index(ctn_ptr).killer_info(),
        post.thrd_mp.dom() == pre.thrd_mp.dom(),
        post.thrd_mp.spec_index(staging_thrd_ptr).view() == (Thread {
            quota_4k: (pre.thrd_mp.spec_index(staging_thrd_ptr).view().quota_4k - 3) as usize,
            temp_allc_cache_4k: Ghost(Set::empty()), reserved_pcid: Ghost(None), ..pre.thrd_mp.spec_index(staging_thrd_ptr).view()
        }),
        post.thrd_mp.spec_index(staging_thrd_ptr).being_killed() == pre.thrd_mp.spec_index(staging_thrd_ptr).being_killed(),
        post.pcid_allc_mp.dom() == pre.pcid_allc_mp.dom(),
        post.inv(),
{
    reveal(create_process_from_staged_pages_eof_transition_framing);
    thread_pcid_counter_reservation_wf_thread_at(pre.ctn_mp, pre.thrd_mp, pre.pcid_allc_mp, pre.pcid_counters_mp, staging_thrd_ptr);
    create_process_from_staged_pages_eof_subsystems_inv(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_memory_management_inv(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    create_process_from_staged_pages_eof_process_management_inv(pre, post, process_pg_ptr, pagetable_pg_ptr, l4_pg_ptr, false, 0, 0, parent_ptr, staging_thrd_ptr, ctn_ptr, pcid_allc_ptr, pcid);
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); };
    assert(pci_function_ownership_wf(post.irt.view(), post.prc_mp, post.pt_mp)) by { reveal(pci_function_ownership_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by {
        reveal(cpu_dirty_map_process_in_cpu_container); reveal(container_cpu_wf); reveal(cpu_dirty_map_process_pcid_match);
    };
    assert(cpu_tlb_wf(post.cpu_tlb, post.pt_mp, post.pt_lower.view(), post.cpu_arr, post.pcid_needflush)) by {
        cpu_dirty_map_wf_implies_nonempty_cache_dirty_tables_in_pagetable_map(pre.prc_mp, pre.pt_mp, pre.cpu_arr, pre.pcid_needflush, pre.cpu_tlb); reveal(cpu_tlb_wf);
    };
    structure_caches_dirty_maps_and_table_structures_unchanged_implies_cpu_structure_cache_wf(pre, post);
}

}
