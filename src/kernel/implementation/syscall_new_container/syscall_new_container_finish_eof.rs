// Module group: `syscall_new_container_allocation_eof`, `syscall_new_container_finish_eof`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use vstd::assert_sets_equal;
use crate::*;

// ---- syscall_new_container_allocation_eof.rs ----
verus! {
/// Result facts of the new-container page allocation from the invariants after it: the staged 2M pages are 2M heads,
/// the staged 4K pages belong to the parent's owned pages, and the thread page is not yet a thread.
pub(super) proof fn allocate_new_container_pages_eof(
    post: KernelK, lctx: &LocalContext, pages_4k: Seq<PagePtr>, perms: Map<PagePtr, LockPerm>, container_page: PagePtr, pcid_allocator_page: PagePtr,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
)
    requires
        post.inv(),
        pages_4k.len() == 9,
        perms.dom() == pages_4k.to_set(),
        allocated_4k_page_lock_perms_wf(perms, &post, lctx, thrd_ptr, ctn_ptr),
        page_ptr_valid(container_page),
        page_ptr_valid(pcid_allocator_page),
        post.pg_arr.spec_index(page_ptr2page_index(container_page)).view().view().state == (PageState::Owned2m { thrd_ptr }),
        post.pg_arr.spec_index(page_ptr2page_index(pcid_allocator_page)).view().view().state == (PageState::Owned2m { thrd_ptr }),
    ensures
        page_index_2m_valid(page_ptr2page_index(container_page)),
        page_index_2m_valid(page_ptr2page_index(pcid_allocator_page)),
        pages_4k.to_set().subset_of(post.ctn_mp.spec_index(ctn_ptr).view().owned_pgs.view()),
        !post.thrd_mp.dom().contains(pages_4k.spec_index(7)),
        page_ptrs_to_indices(pages_4k) == set![
            page_ptr2page_index(pages_4k.spec_index(0)), page_ptr2page_index(pages_4k.spec_index(1)), page_ptr2page_index(pages_4k.spec_index(2)),
            page_ptr2page_index(pages_4k.spec_index(3)), page_ptr2page_index(pages_4k.spec_index(4)), page_ptr2page_index(pages_4k.spec_index(5)),
            page_ptr2page_index(pages_4k.spec_index(6)), page_ptr2page_index(pages_4k.spec_index(7)), page_ptr2page_index(pages_4k.spec_index(8)),
        ],
{
    page_ptr_roundtrip();
    assert(page_index_2m_valid(page_ptr2page_index(container_page)) && page_index_2m_valid(page_ptr2page_index(pcid_allocator_page))) by { reveal(hugepage_2m_wf); };
    assert(pages_4k.to_set().subset_of(post.ctn_mp.spec_index(ctn_ptr).view().owned_pgs.view())) by { pages_4k.to_set_ensures(); reveal(container_owned_pages_wf); };
    assert(!post.thrd_mp.dom().contains(pages_4k.spec_index(7))) by {
        assert(perms.dom().contains(pages_4k.spec_index(7))) by { pages_4k.to_set_ensures(); };
        reveal(thread_pages_wf);
    };
    assert(page_ptrs_to_indices(pages_4k) == set![
        page_ptr2page_index(pages_4k.spec_index(0)), page_ptr2page_index(pages_4k.spec_index(1)), page_ptr2page_index(pages_4k.spec_index(2)),
        page_ptr2page_index(pages_4k.spec_index(3)), page_ptr2page_index(pages_4k.spec_index(4)), page_ptr2page_index(pages_4k.spec_index(5)),
        page_ptr2page_index(pages_4k.spec_index(6)), page_ptr2page_index(pages_4k.spec_index(7)), page_ptr2page_index(pages_4k.spec_index(8)),
    ]) by {
        let mapped = pages_4k.map_values(|pg_ptr: PagePtr| page_ptr2page_index(pg_ptr));
        assert(mapped.to_set().contains(mapped.spec_index(0)) && mapped.to_set().contains(mapped.spec_index(1)) && mapped.to_set().contains(mapped.spec_index(2))
            && mapped.to_set().contains(mapped.spec_index(3)) && mapped.to_set().contains(mapped.spec_index(4)) && mapped.to_set().contains(mapped.spec_index(5))
            && mapped.to_set().contains(mapped.spec_index(6)) && mapped.to_set().contains(mapped.spec_index(7)) && mapped.to_set().contains(mapped.spec_index(8))) by { mapped.to_set_ensures(); };
        assert_sets_equal!(page_ptrs_to_indices(pages_4k) == set![
            page_ptr2page_index(pages_4k.spec_index(0)), page_ptr2page_index(pages_4k.spec_index(1)), page_ptr2page_index(pages_4k.spec_index(2)),
            page_ptr2page_index(pages_4k.spec_index(3)), page_ptr2page_index(pages_4k.spec_index(4)), page_ptr2page_index(pages_4k.spec_index(5)),
            page_ptr2page_index(pages_4k.spec_index(6)), page_ptr2page_index(pages_4k.spec_index(7)), page_ptr2page_index(pages_4k.spec_index(8)),
        ], pg_idx => { mapped.to_set_ensures(); });
    };
}
} // verus!

// ---- syscall_new_container_finish_eof.rs ----
verus! {
/// Releasing the staged backing-page locks: only page lock states change.
#[verifier::opaque]
pub(super) open spec fn finish_staged_container_publish_eof_transition_framing(pre: KernelK, post: KernelK) -> bool {
    &&& post == (KernelK { pg_arr: post.pg_arr, ..pre })
    &&& page_invariant_fields_unchanged(pre.pg_arr, post.pg_arr)
}

/// Closes every kernel invariant after the page-lock releases from the entry invariants, the summary, and the
/// page-array representation `release_container_backing_page_locks` guarantees.
pub(super) proof fn finish_staged_container_publish_eof(pre: KernelK, post: KernelK)
    requires
        pre.inv(),
        finish_staged_container_publish_eof_transition_framing(pre, post),
        page_array_wf(post.pg_arr),
    ensures post.inv(),
{
    reveal(finish_staged_container_publish_eof_transition_framing);
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_page_invariant_fields(pre, post); };
}

/// Releasing five staged backing-page locks: only those entries' lock states change.
#[verifier::opaque]
pub(super) open spec fn release_backing_page_lock_group_eof_transition_framing(pre: PageLockedArray, post: PageLockedArray, indices: (PageIndex, PageIndex, PageIndex, PageIndex, PageIndex)) -> bool {
    &&& post.inv()
    &&& page_invariant_fields_unchanged(pre, post)
    &&& forall|index: PageIndex| #![trigger post.spec_index(index)] index_valid(NUM_PAGES, index) && !set![indices.0, indices.1, indices.2, indices.3, indices.4].contains(index)
        ==> post.spec_index(index) == pre.spec_index(index)
    &&& post.spec_index(indices.0).view().inv() && post.spec_index(indices.1).view().inv() && post.spec_index(indices.2).view().inv()
    &&& post.spec_index(indices.3).view().inv() && post.spec_index(indices.4).view().inv()
}

/// Closes the page-array representation after five backing-page unlocks from the entry representation and the summary.
pub(super) proof fn release_backing_page_lock_group_eof(pre: PageLockedArray, post: PageLockedArray, indices: (PageIndex, PageIndex, PageIndex, PageIndex, PageIndex))
    requires
        page_array_wf(pre),
        release_backing_page_lock_group_eof_transition_framing(pre, post, indices),
    ensures page_array_wf(post),
{ reveal(release_backing_page_lock_group_eof_transition_framing); reveal(page_array_wf); }
} // verus!
