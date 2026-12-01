//! The complete stale-window writeback on a shared or exclusive root.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn replace_window_stale_cpus_carries_holdings<const WRITE: bool>(
    section_start: KernelK, krnl: &mut KernelK, root: RwLockPageTableRoot, Ghost(update): Ghost<WindowStaleUpdate>,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(table_perm): Tracked<Option<&LockPerm>>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        WRITE == typed_lock_map_contains_mode(lctx.pagetable_lock_map(), root, TypedLockMode::Write),
        WRITE ==> table_perm is Some && table_perm.unwrap().state() is WriteLock && table_perm.unwrap().thread_id() == lctx.thread_id(),
        WRITE ==> old(krnl).pt_mp.spec_index(root).write_lock_perm_match(table_perm.unwrap()),
        old(krnl).inv(),
        old(krnl).pt_mp.dom().contains(root),
        typed_lock_maps_aligned(old(krnl), lctx),
        update is Set ==> WRITE || lctx.pagetable_window_lock_map().dom().contains((root, update->Set_window)),
        update is Set ==> (whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_view(update->Set_window).stale_cpus is Some
            ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_view(update->Set_window).stale_cpus->Some_0.subset_of(update->Set_cpus))
            || cpu_tlb_wf(old(krnl).cpu_tlb, old(krnl).pt_mp, old(krnl).pt_lower.view().insert(root, PageTableLower {
            window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root), WRITE, lctx.thread_id()),
            ..whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower }), old(krnl).cpu_arr, old(krnl).pcid_needflush),
        update is RemoveCpu ==> ({
            let cpu_id = update->RemoveCpu_cpu_id;
            let pcid = old(krnl).pt_mp.spec_index(root).view().higher.pcid->Some_0;
            &&& old(krnl).pt_mp.spec_index(root).view().higher.pcid is Some
            &&& index_valid(NUM_CPUS, cpu_id) && pcid_valid(pcid) && pcid != KERNEL_DEFAULT_PCID
            &&& old(krnl).cpu_tlb.spec_index((cpu_id, pcid)).is_empty()
                || (old(krnl).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid)
                || (old(krnl).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid) is Some && old(krnl).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid).unwrap().pagetable_ptr != root)
            || single_cpu_single_pcid_tlb_subset_of_present_pagetable(old(krnl).cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root))
            || (!WRITE
                && single_tlb_held_window_entries_present(old(krnl).cpu_tlb.spec_index((cpu_id, pcid)), whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root), lctx.thread_id()))
        }) || cpu_tlb_wf(old(krnl).cpu_tlb, old(krnl).pt_mp, old(krnl).pt_lower.view().insert(root, PageTableLower {
            window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root), WRITE, lctx.thread_id()),
            ..whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower }), old(krnl).cpu_arr, old(krnl).pcid_needflush),
        update is Set ==> (whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_view(update->Set_window).stale_cpus is Some
            ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_view(update->Set_window).stale_cpus->Some_0.subset_of(update->Set_cpus))
            || structure_cache_wf(old(krnl).cpu_tlb, old(krnl).pt_mp, old(krnl).pt_lower.view().insert(root, PageTableLower {
            window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root), WRITE, lctx.thread_id()),
            ..whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower }), old(krnl).cpu_arr, old(krnl).pcid_needflush),
        update is RemoveCpu ==> ({
            let cpu_id = update->RemoveCpu_cpu_id;
            let pcid = old(krnl).pt_mp.spec_index(root).view().higher.pcid->Some_0;
            let dirty_entry = old(krnl).cpu_arr.spec_index(cpu_id).view().view().tlb_dirty_bitmap().spec_index(pcid);
            ||| old(krnl).cpu_tlb.structure_cache((cpu_id, pcid)).is_empty()
            ||| old(krnl).pcid_needflush.spec_index(cpu_id, pcid).view().needflush && old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid != pcid
            ||| dirty_entry is Some && dirty_entry.unwrap().pagetable_ptr != root
            ||| single_structure_cache_subset_of_present_pagetable(old(krnl).cpu_tlb.structure_cache((cpu_id, pcid)), whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root))
        }) || structure_cache_wf(old(krnl).cpu_tlb, old(krnl).pt_mp, old(krnl).pt_lower.view().insert(root, PageTableLower {
            window_stale_cpus: window_stale_cpus_after(update, whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root), WRITE, lctx.thread_id()),
            ..whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower }), old(krnl).cpu_arr, old(krnl).pcid_needflush),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.replace_window_stale_cpus::<WRITE>(root, Ghost(update), Tracked(lctx), Tracked(table_perm));
    proof {
        assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
            crate::consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept(
                section_start, *old(krnl), *krnl, lctx.thread_id());
        };
    }
}

}
