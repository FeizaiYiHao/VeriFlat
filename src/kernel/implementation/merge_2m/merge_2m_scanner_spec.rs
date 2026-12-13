#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::merge_2m_cursor_queue::*;

verus! {
/// The 4K pages on the `NUM_CPUS + 1` merge source lists of the 4K allocator.
pub open spec fn merge_2m_source_pages(allocator_state: PageAllocator<ALLOCATOR_SIZE_4K>) -> Set<PagePtr> {
    Seq::new((NUM_CPUS + 1) as nat, |source_idx: int| allocator_state.merge_2m_source_list(source_idx as usize).view().to_set())
        .fold_left(Set::<PagePtr>::empty(), |pages: Set<PagePtr>, source: Set<PagePtr>| pages.union(source))
}

/// The 2M-aligned head indices whose 512 4K pages all lie in `pages`.
pub open spec fn merge_2m_complete_heads(pages: Set<PagePtr>) -> Set<PageIndex> {
    Set::<PageIndex>::range(0, NUM_PAGES).filter(|head: PageIndex| page_index_2m_valid(head)
        && pages.contains(spec_page_index2page_ptr(head)) && forall|p_i: PageIndex| #![trigger spec_page_index2page_ptr(p_i)] head <= p_i < head + 512 ==>
            pages.contains(spec_page_index2page_ptr(p_i)))
}

pub open spec fn merge_2m_cursor_suffix(allocator_state: PageAllocator<ALLOCATOR_SIZE_4K>, cursor: Merge2mCursor) -> Set<PagePtr> {
    let list = allocator_state.merge_2m_source_list(cursor.source);
    if cursor.node is None { Set::<PagePtr>::empty() } else { list.view().skip(list.addr_list.view().index_of(cursor.node->Some_0)).to_set() }
}
}
