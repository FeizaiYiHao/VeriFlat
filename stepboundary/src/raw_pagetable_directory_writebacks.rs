//! The actual page-table producers in their original permissions.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

#[verifier::opaque]
spec fn pagetable_map_remove_table_page_eof_transition_framing(
    pre: KernelK, post: KernelK, root: RwLockPageTableRoot, scan: StructureScan, actor: LockThreadId,
) -> bool {
    let a = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root);
    let b = whole_pagetable(post.pt_mp, post.pt_lower.view(), root);
    &&& post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, ..pre })
    &&& post.pt_mp.unchanged_except(&pre.pt_mp, root)
    &&& pre.pt_mp.spec_index(root).wlocked_by_thread(actor)
    &&& post.pt_mp.spec_index(root).locking_thread() == pre.pt_mp.spec_index(root).locking_thread()
    &&& post.pt_mp.spec_index(root).being_killed() == pre.pt_mp.spec_index(root).being_killed()
    &&& post.pt_mp.spec_index(root).view().lower_backup.view() == b.lower
    &&& post.pt_lower.view() == pre.pt_lower.view().insert(root, b.lower)
    &&& forall|peer: RwLockPageTableRoot| #![trigger post.pt_mp.lock_id_by_key(peer)]
        pre.pt_mp.dom().contains(peer) ==> post.pt_mp.lock_id_by_key(peer) == pre.pt_mp.lock_id_by_key(peer)
    &&& b.page_closure() == a.page_closure().remove(scan.spec_table_page()->Some_0)
    &&& b.mapping_4k() == a.mapping_4k()
    &&& b.mapping_2m() == a.mapping_2m()
    &&& b.mapping_1g() == a.mapping_1g()
    &&& a.kernel_l4_end() == b.kernel_l4_end()
    &&& b.higher.table_stale_cpus == a.higher.table_stale_cpus
    &&& b.higher.pci == a.higher.pci
    &&& !(scan is L2) ==> b.lower.window_stale_cpus == a.lower.window_stale_cpus
    &&& scan is L2 ==> b.lower.window_stale_cpus == a.lower.window_stale_cpus.filter_keys(
        |k: (PageMapPtr, L2Index)| k.0 != scan->L2_l2_p)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId|
        #![trigger b.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            ==> b.window_locked_by_thread(l4i, l3i, l2i, t) == a.window_locked_by_thread(l4i, l3i, l2i, t)
    &&& forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, t: LockThreadId|
        #![trigger a.window_locked_by_thread(l4i, l3i, l2i, t)]
        pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && a.kernel_l4_end() <= l4i
            && a.window_locked_by_thread(l4i, l3i, l2i, t) ==> t == actor
}

proof fn pagetable_map_remove_table_page_eof_implies_other_threads_holdings_kept(
    section_start: KernelK, pre: KernelK, post: KernelK, root: RwLockPageTableRoot, scan: StructureScan, actor: LockThreadId,
)
    requires
        pagetable_map_remove_table_page_eof_transition_framing(pre, post, root, scan, actor),
        other_threads_holdings_kept(section_start, pre, actor),
    ensures
        other_threads_holdings_kept(section_start, post, actor),
{
    assert(table_owners_and_windows_kept(section_start, post, actor)) by {
        reveal(pagetable_map_remove_table_page_eof_transition_framing);
        reveal(other_threads_holdings_kept);
        broadcast use vstd::map::axiom_map_insert_different;
    };
    assert(other_threads_holdings_kept(section_start, post, actor)) by {
        reveal(pagetable_map_remove_table_page_eof_transition_framing);
        reveal(other_threads_holdings_kept);
    };
}

pub fn pagetable_map_remove_table_page_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK,
    pagetable_ptr: RwLockPageTableRoot, scan: StructureScan, cpu_tlb: &CpuTLB, cpu_arr: &CpuLockedArray, needflush: &PcidNeedFlushArray, Tracked(window_perm): Tracked<&LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(pagetable_lock_perm): Tracked<&LockPerm>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        pagetable_perms_wf(old(krnl).pt_mp),
        pagetable_lower_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_holders_hold_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_hidden_leaves_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_hidden_l1_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_stale_cpus_only_when_locked(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        pagetable_window_typed_lock_map_aligned(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(lctx).pagetable_window_lock_map(), old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        pagetable_lower_backup_wf(old(krnl).pt_mp, old(krnl).pt_lower.view()),
        old(krnl).pt_mp.dom().contains(pagetable_ptr),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Write),
        pagetable_lock_perm.state() is WriteLock,
        pagetable_lock_perm.thread_id() == old(lctx).thread_id(),
        pagetable_lock_perm.lock_id() == old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread()->Write_lock_id,
        old(lctx).kernel_view_locking_state() is Acquire,
        pagetable_table_stale_cpus_only_when_write_locked(old(krnl).pt_mp),
        page_mappings_pagetable_wf(old(krnl).pt_mp, old(krnl).pt_lower.view(), old(krnl).pg_arr),
        forall|p_i: PageIndex, va: VAddr| #![trigger old(krnl).pg_arr.spec_index(p_i).view().view().mappings().contains((pagetable_ptr, va))]
            index_valid(NUM_PAGES, p_i) && old(krnl).pg_arr.spec_index(p_i).view().view().is_mapped() ==> !old(krnl).pg_arr.spec_index(p_i).view().view().mappings().contains((pagetable_ptr, va)),
        whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).structure_scan_wf(scan),
        scan.spec_table_page() is Some,
        scan is L1 ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.window_stale_cpus.dom().contains((scan->L1_l2_p, scan->L1_l2i)),
        scan is L2 ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).lower.hidden_l1_tables_in_locked_windows(),
        table_page_unreferenced_by_structure_caches(*cpu_tlb, *cpu_arr, *needflush, scan.spec_table_page()->Some_0),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = pagetable_map_remove_table_page(&mut krnl.pt_mp, Tracked(krnl.pt_lower.borrow_mut()), pagetable_ptr, scan, &krnl.pg_arr, cpu_tlb, cpu_arr, needflush, Tracked(window_perm), Tracked(lctx), Tracked(pagetable_lock_perm));
    proof {
        let actor = old(lctx).thread_id();
        assert(pagetable_map_remove_table_page_eof_transition_framing(*old(krnl), *krnl, pagetable_ptr, scan, actor)) by {
            reveal(pagetable_map_remove_table_page_eof_transition_framing);
            broadcast use pagetable_window_holders_hold_pagetable_at;
        };
        assert(other_threads_holdings_kept(section_start, *krnl, actor)) by {
            pagetable_map_remove_table_page_eof_implies_other_threads_holdings_kept(
                section_start, *old(krnl), *krnl, pagetable_ptr, scan, actor);
        };
    }
    ret
}

}
