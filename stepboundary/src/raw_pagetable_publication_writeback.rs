//! Complete publication of a staged, initially empty page table and its lower half.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn retype_page_to_pagetable_and_insert_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, pg_ptr: PagePtr, higher: PageTableHigher, Tracked(lower): Tracked<PageTableLower>,
    Tracked(page_perm): Tracked<PagePerm4k>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).pt_mp.perms_wf(),
        !old(krnl).pt_mp.dom().contains(pg_ptr),
        page_perm.is_init(),
        page_perm.addr() == pg_ptr,
        page_ptr_valid(pg_ptr),
        (WholePageTable { higher, lower }).wf(),
        (WholePageTable { higher, lower }).is_empty(),
        old(krnl).pt_mp.typed_lock_map_aligned(old(lctx).pagetable_lock_map(), old(lctx).thread_id()),
        old(lctx).kernel_view_locking_state() is Acquire,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.retype_page_to_pagetable_and_insert(pg_ptr, higher, Tracked(lower), Tracked(page_perm), Tracked(lctx));
    proof {
        assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
            assert(table_roots_kept(section_start, *krnl, old(lctx).thread_id())) by {
                broadcast use vstd::map::axiom_map_insert_different;
            };
            assert(table_owners_and_windows_kept(section_start, *krnl, old(lctx).thread_id())) by {
                broadcast use PageTableHigher::wf_l4_at;
            };
        };
    }
    ret
}

}
