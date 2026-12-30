// Module group: `merge_2m_commit_scanner_eof`, `merge_2m_commit_eof_complete_heads`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_sets_equal, assert_sets_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::merge_2m_commit_spec::*;
#[cfg(verus_keep_ghost)]
use super::merge_2m_scanner::*;
#[cfg(verus_keep_ghost)]
use super::merge_2m_scanner_spec::*;
#[cfg(verus_keep_ghost)]
use super::merge_2m_cursor_queue::*;
#[cfg(verus_keep_ghost)]
use super::merge_2m_set_folds::*;
#[cfg(verus_keep_ghost)]
use super::merge_2m_scan::*;

// ---- merge_2m_commit_scanner_eof.rs ----
verus! {
pub broadcast proof fn merge_2m_commit_eof_implies_cursor_wf_and_suffix_unchanged(pre: KernelK, post: KernelK, thread: RwLockThreadPtr,
    allocator_4k: RwLockPageAllocatorPtr, allocator_2m: RwLockPageAllocatorPtr, scanner: Merge2mScanner, i: int)
    requires
        pre.inv(),
        pre.allc_4k_mp.dom().contains(allocator_4k),
        scanner.wf(pre.allc_4k_mp.spec_index(allocator_4k)),
        scanner.candidate.sources.len() == 512,
        scanner.returned_heads.view().contains(scanner.candidate.head),
        merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, scanner.candidate),
        post.allc_4k_mp.spec_index(allocator_4k).wf(),
        0 <= i < scanner.queue.cursors.view().len(),
    ensures
        #![trigger merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, scanner.candidate),
            merge_2m_cursor_suffix(post.allc_4k_mp.spec_index(allocator_4k), scanner.queue.cursors.view().spec_index(i))]
        #![trigger merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, scanner.candidate),
            Merge2mScanner::cursor_wf(post.allc_4k_mp.spec_index(allocator_4k), scanner.queue.cursors.view().spec_index(i))]
        ({
            let cursor = scanner.queue.cursors.view().spec_index(i);
            &&& Merge2mScanner::cursor_wf(post.allc_4k_mp.spec_index(allocator_4k), cursor)
            &&& merge_2m_cursor_suffix(post.allc_4k_mp.spec_index(allocator_4k), cursor)
                == merge_2m_cursor_suffix(pre.allc_4k_mp.spec_index(allocator_4k), cursor)
        }),
{
    let cursors = scanner.queue.cursors.view();
    let before_allocator = pre.allc_4k_mp.spec_index(allocator_4k);
    let after_allocator = post.allc_4k_mp.spec_index(allocator_4k);
    let cursor = cursors.spec_index(i);
    let before = before_allocator.merge_2m_source_list(cursor.source);
    let after = after_allocator.merge_2m_source_list(cursor.source);
    let region = Set::<PageIndex>::range(scanner.candidate.head, (scanner.candidate.head + 512) as usize);
    page_ptr_roundtrip(); page_index_roundtrip();
    before.wf_implies_view_len_eq_len(); after.wf_implies_view_len_eq_len();
    if cursor.node is Some {
        let node = cursor.node.unwrap();
        let before_sets = cursors.map_values(|cursor: Merge2mCursor| merge_2m_cursor_suffix(before_allocator, cursor));
        sequence_union_fold_implies_entry_subset(before_sets, i);
        assert(before_sets.fold_left(Set::<PagePtr>::empty(), |pages: Set<PagePtr>, added: Set<PagePtr>| pages.union(added))
            == scanner.unscanned_pages(before_allocator)) by { reveal(Merge2mScanner::unscanned_pages); };
        assert(!region.contains(spec_page_ptr2page_index(cursor.pg_ptr))) by {
            if region.contains(spec_page_ptr2page_index(cursor.pg_ptr)) {
                scanner.scanner_wf_at(before_allocator, scanner.candidate.head, (spec_page_ptr2page_index(cursor.pg_ptr) - scanner.candidate.head) as usize);
            }
        };
        after.wf_map_at(node); after.wf_perms_at(node);
        after.addr_list.view().index_of_first_ensures(node);
        after.wf_value_list_at(after.addr_list.view().index_of(node));
        assert_sets_equal!(merge_2m_cursor_suffix(after_allocator, cursor), merge_2m_cursor_suffix(before_allocator, cursor), pointer => {
            if merge_2m_cursor_suffix(before_allocator, cursor).contains(pointer) {
                merge_2m_commit_eof_implies_cursor_suffix_member_kept(pre, post, thread, allocator_4k, allocator_2m, scanner, i, pointer);
            }
            if merge_2m_cursor_suffix(after_allocator, cursor).contains(pointer) {
                merge_2m_commit_eof_implies_cursor_suffix_member_not_added(pre, post, thread, allocator_4k, allocator_2m, scanner, i, pointer);
            }
        });
    }
    assert(Merge2mScanner::cursor_wf(after_allocator, cursor)) by {
        if cursor.node is Some {
            let position = after.addr_list.view().index_of(cursor.node.unwrap());
            after.view().skip(position).to_set_ensures();
            vstd::seq_lib::lemma_seq_skip_index(after.view(), position, 0);
            after.view().skip(position).lemma_index_contains(0);
        }
    };
}

/// EOF closure of the merge commit at one page of cursor `i`'s suffix: a page of the suffix before the commit stays in it (no page of
/// the merged region lies at or after a cursor).
proof fn merge_2m_commit_eof_implies_cursor_suffix_member_kept(pre: KernelK, post: KernelK, thread: RwLockThreadPtr,
    allocator_4k: RwLockPageAllocatorPtr, allocator_2m: RwLockPageAllocatorPtr, scanner: Merge2mScanner, i: int, pointer: PagePtr)
    requires
        pre.inv(),
        pre.allc_4k_mp.dom().contains(allocator_4k),
        scanner.wf(pre.allc_4k_mp.spec_index(allocator_4k)),
        scanner.candidate.sources.len() == 512,
        scanner.returned_heads.view().contains(scanner.candidate.head),
        merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, scanner.candidate),
        post.allc_4k_mp.spec_index(allocator_4k).wf(),
        0 <= i < scanner.queue.cursors.view().len(),
        scanner.queue.cursors.view().spec_index(i).node is Some,
        merge_2m_cursor_suffix(pre.allc_4k_mp.spec_index(allocator_4k), scanner.queue.cursors.view().spec_index(i)).contains(pointer),
    ensures
        merge_2m_cursor_suffix(post.allc_4k_mp.spec_index(allocator_4k), scanner.queue.cursors.view().spec_index(i)).contains(pointer),
{
    let cursors = scanner.queue.cursors.view();
    let before_allocator = pre.allc_4k_mp.spec_index(allocator_4k);
    let after_allocator = post.allc_4k_mp.spec_index(allocator_4k);
    let before_sets = cursors.map_values(|cursor: Merge2mCursor| merge_2m_cursor_suffix(before_allocator, cursor));
    let region = Set::<PageIndex>::range(scanner.candidate.head, (scanner.candidate.head + 512) as usize);
    sequence_union_fold_implies_entry_subset(before_sets, i);
    assert(before_sets.fold_left(Set::<PagePtr>::empty(), |pages: Set<PagePtr>, added: Set<PagePtr>| pages.union(added))
        == scanner.unscanned_pages(before_allocator)) by { reveal(Merge2mScanner::unscanned_pages); };
    page_ptr_roundtrip(); page_index_roundtrip();
    let cursor = cursors.spec_index(i);
    let before = before_allocator.merge_2m_source_list(cursor.source);
    let after = after_allocator.merge_2m_source_list(cursor.source);
    before.wf_implies_view_len_eq_len(); after.wf_implies_view_len_eq_len();
    let node = cursor.node.unwrap();
    let position = before.addr_list.view().index_of(node);
    assert(!region.contains(spec_page_ptr2page_index(cursor.pg_ptr))) by {
        if region.contains(spec_page_ptr2page_index(cursor.pg_ptr)) {
            scanner.scanner_wf_at(before_allocator, scanner.candidate.head, (spec_page_ptr2page_index(cursor.pg_ptr) - scanner.candidate.head) as usize);
        }
    };
    before.wf_map_at(node); after.wf_map_at(node); after.wf_perms_at(node);
    let new_position = after.addr_list.view().index_of(node);
    after.addr_list.view().index_of_first_ensures(node);
    after.wf_value_list_at(new_position);
    before.view().skip(position).to_set_ensures(); after.view().skip(new_position).to_set_ensures();
    let old_index = before.view().skip(position).index_of(pointer);
    vstd::seq_lib::lemma_seq_skip_index(before.view(), position, old_index);
    vstd::seq_lib::lemma_seq_skip_contains(before.view(), position, pointer);
    if cursor.source < NUM_CPUS { allocator_free_page_ptrs_wf_cache_at(pre.allc_4k_mp, allocator_4k, cursor.source, pointer); }
    else { allocator_free_page_ptrs_wf_global_at(pre.allc_4k_mp, allocator_4k, pointer); }
    assert(!region.contains(spec_page_ptr2page_index(pointer))) by {
        if region.contains(spec_page_ptr2page_index(pointer)) {
            scanner.scanner_wf_at(before_allocator, scanner.candidate.head, (spec_page_ptr2page_index(pointer) - scanner.candidate.head) as usize);
            scanner.consumed_unscanned_order_wf_at(before_allocator, pointer, cursor.pg_ptr);
        }
    };
    after.view().index_of_first_ensures(pointer);
    let new_index = after.view().index_of(pointer);
    after.view().lemma_index_contains(new_index);
    vstd::seq_lib::lemma_seq_skip_index(after.view(), new_position, new_index - new_position);
}

/// EOF closure of the merge commit at one page of cursor `i`'s suffix: the commit only removes pages, so a page of the suffix after the
/// commit was in it before.
proof fn merge_2m_commit_eof_implies_cursor_suffix_member_not_added(pre: KernelK, post: KernelK, thread: RwLockThreadPtr,
    allocator_4k: RwLockPageAllocatorPtr, allocator_2m: RwLockPageAllocatorPtr, scanner: Merge2mScanner, i: int, pointer: PagePtr)
    requires
        pre.inv(),
        pre.allc_4k_mp.dom().contains(allocator_4k),
        scanner.wf(pre.allc_4k_mp.spec_index(allocator_4k)),
        scanner.candidate.sources.len() == 512,
        scanner.returned_heads.view().contains(scanner.candidate.head),
        merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, scanner.candidate),
        post.allc_4k_mp.spec_index(allocator_4k).wf(),
        0 <= i < scanner.queue.cursors.view().len(),
        scanner.queue.cursors.view().spec_index(i).node is Some,
        merge_2m_cursor_suffix(post.allc_4k_mp.spec_index(allocator_4k), scanner.queue.cursors.view().spec_index(i)).contains(pointer),
    ensures
        merge_2m_cursor_suffix(pre.allc_4k_mp.spec_index(allocator_4k), scanner.queue.cursors.view().spec_index(i)).contains(pointer),
{
    let cursors = scanner.queue.cursors.view();
    let before_allocator = pre.allc_4k_mp.spec_index(allocator_4k);
    let after_allocator = post.allc_4k_mp.spec_index(allocator_4k);
    let before_sets = cursors.map_values(|cursor: Merge2mCursor| merge_2m_cursor_suffix(before_allocator, cursor));
    let region = Set::<PageIndex>::range(scanner.candidate.head, (scanner.candidate.head + 512) as usize);
    sequence_union_fold_implies_entry_subset(before_sets, i);
    assert(before_sets.fold_left(Set::<PagePtr>::empty(), |pages: Set<PagePtr>, added: Set<PagePtr>| pages.union(added))
        == scanner.unscanned_pages(before_allocator)) by { reveal(Merge2mScanner::unscanned_pages); };
    let cursor = cursors.spec_index(i);
    let before = before_allocator.merge_2m_source_list(cursor.source);
    let after = after_allocator.merge_2m_source_list(cursor.source);
    before.wf_implies_view_len_eq_len(); after.wf_implies_view_len_eq_len();
    let node = cursor.node.unwrap();
    let position = before.addr_list.view().index_of(node);
    assert(!region.contains(spec_page_ptr2page_index(cursor.pg_ptr))) by {
        if region.contains(spec_page_ptr2page_index(cursor.pg_ptr)) {
            scanner.scanner_wf_at(before_allocator, scanner.candidate.head, (spec_page_ptr2page_index(cursor.pg_ptr) - scanner.candidate.head) as usize);
        }
    };
    before.wf_map_at(node); after.wf_map_at(node); after.wf_perms_at(node);
    let new_position = after.addr_list.view().index_of(node);
    after.addr_list.view().index_of_first_ensures(node);
    after.wf_value_list_at(new_position);
    before.view().skip(position).to_set_ensures(); after.view().skip(new_position).to_set_ensures();
    after.view().skip(new_position).index_of_first_ensures(pointer);
    let new_index = after.view().skip(new_position).index_of(pointer);
    vstd::seq_lib::lemma_seq_skip_index(after.view(), new_position, new_index);
    before.view().index_of_first_ensures(pointer);
    let old_index = before.view().index_of(pointer);
    before.view().lemma_index_contains(old_index);
    vstd::seq_lib::lemma_seq_skip_index(before.view(), position, old_index - position);
}

pub proof fn merge_2m_commit_eof_implies_scanner_wf(pre: KernelK, post: KernelK, thread: RwLockThreadPtr,
    allocator_4k: RwLockPageAllocatorPtr, allocator_2m: RwLockPageAllocatorPtr, scanner: Merge2mScanner)
    requires
        pre.inv(),
        pre.allc_4k_mp.dom().contains(allocator_4k),
        scanner.wf(pre.allc_4k_mp.spec_index(allocator_4k)),
        scanner.candidate.sources.len() == 512,
        scanner.returned_heads.view().contains(scanner.candidate.head),
        merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, scanner.candidate),
        post.allc_4k_mp.spec_index(allocator_4k).wf(),
    ensures
        scanner.wf(post.allc_4k_mp.spec_index(allocator_4k)),
{
    let cursors = scanner.queue.cursors.view();
    let before_allocator = pre.allc_4k_mp.spec_index(allocator_4k);
    let after_allocator = post.allc_4k_mp.spec_index(allocator_4k);
    let before_suffix = |cursor: Merge2mCursor| merge_2m_cursor_suffix(before_allocator, cursor);
    let after_suffix = |cursor: Merge2mCursor| merge_2m_cursor_suffix(after_allocator, cursor);
    let before_sets = cursors.map_values(before_suffix);
    let after_sets = cursors.map_values(after_suffix);
    page_ptr_roundtrip(); page_index_roundtrip();
    broadcast use merge_2m_commit_eof_implies_cursor_wf_and_suffix_unchanged;
    assert_seqs_equal!(after_sets, before_sets);
    assert(scanner.unscanned_pages(after_allocator) == scanner.unscanned_pages(before_allocator)) by { reveal(Merge2mScanner::unscanned_pages); };
    assert(scanner.wf(after_allocator)) by {
        broadcast use Seq::to_set_ensures;
        sequence_pointwise_subset_implies_union_fold_subset(Seq::new((NUM_CPUS + 1) as nat, |source: int| before_allocator.merge_2m_source_list(source as usize).view().to_set()),
            Seq::new((NUM_CPUS + 1) as nat, |source: int| after_allocator.merge_2m_source_list(source as usize).view().to_set()));
    };
}
}

// ---- merge_2m_commit_eof_complete_heads.rs ----
verus! {
pub broadcast proof fn merge_2m_commit_eof_implies_region_page_left_source(pre: KernelK, post: KernelK, thread: RwLockThreadPtr,
    allocator_4k: RwLockPageAllocatorPtr, allocator_2m: RwLockPageAllocatorPtr, candidate: Merge2mCandidate, source: usize, pointer: PagePtr)
    requires
        pre.inv(),
        pre.allc_4k_mp.dom().contains(allocator_4k),
        candidate.wf(),
        candidate.sources.len() == 512,
        forall|index: PageIndex| #![trigger pre.pg_arr.spec_index(index)] candidate.head <= index < candidate.head + 512 ==> {
            let source = candidate.sources.view().spec_index(index as int - candidate.head as int) as usize;
            &&& index_valid(NUM_PAGES, index)
            &&& pre.pg_arr.spec_index(index).view().view().state == PageState::Free4k { allc_ptr: Ghost(allocator_4k), state:
                if source < NUM_CPUS { FreePageAllocatorState::PerCpuCache { cpu_id: source } } else { FreePageAllocatorState::GlobalList } }
        },
        merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, candidate),
        source <= NUM_CPUS,
        Set::<PageIndex>::range(candidate.head, (candidate.head + 512) as usize).contains(spec_page_ptr2page_index(pointer)),
    ensures
        #![trigger merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, candidate),
            post.allc_4k_mp.spec_index(allocator_4k).merge_2m_source_list(source).view().contains(pointer)]
        !post.allc_4k_mp.spec_index(allocator_4k).merge_2m_source_list(source).view().contains(pointer),
{
    if pre.allc_4k_mp.spec_index(allocator_4k).merge_2m_source_list(source).view().contains(pointer) {
        if source < NUM_CPUS {
            allocator_free_page_ptrs_wf_cache_at(pre.allc_4k_mp, allocator_4k, source, pointer); allocator_4k_free_lists_wf_cache_at(pre.allc_4k_mp, pre.pg_arr, allocator_4k, source, pointer);
        } else {
            allocator_free_page_ptrs_wf_global_at(pre.allc_4k_mp, allocator_4k, pointer); allocator_4k_free_lists_wf_global_at(pre.allc_4k_mp, pre.pg_arr, allocator_4k, pointer);
        }
        page_ptr_valid_implies_page_index_valid(); page_ptr_roundtrip();
    }
}

pub proof fn merge_2m_commit_eof_implies_source_region_removed(pre: KernelK, post: KernelK, thread: RwLockThreadPtr,
    allocator_4k: RwLockPageAllocatorPtr, allocator_2m: RwLockPageAllocatorPtr, candidate: Merge2mCandidate)
    requires
        pre.inv(),
        pre.allc_4k_mp.dom().contains(allocator_4k),
        pre.allc_2m_mp.dom().contains(allocator_2m),
        pre.thrd_mp.dom().contains(thread),
        candidate.wf(),
        candidate.sources.len() == 512,
        page_index_2m_valid(candidate.head),
        forall|index: PageIndex| #![trigger pre.pg_arr.spec_index(index)] candidate.head <= index < candidate.head + 512 ==> {
            let source = candidate.sources.view().spec_index(index as int - candidate.head as int) as usize;
            &&& index_valid(NUM_PAGES, index)
            &&& pre.pg_arr.spec_index(index).view().view().state == PageState::Free4k { allc_ptr: Ghost(allocator_4k), state:
                if source < NUM_CPUS { FreePageAllocatorState::PerCpuCache { cpu_id: source } } else { FreePageAllocatorState::GlobalList } }
        },
        merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, candidate),
    ensures
        merge_2m_source_pages(post.allc_4k_mp.spec_index(allocator_4k)) == merge_2m_source_pages(pre.allc_4k_mp.spec_index(allocator_4k))
            .filter(|pointer: PagePtr| !Set::<PageIndex>::range(candidate.head, (candidate.head + 512) as usize).contains(spec_page_ptr2page_index(pointer))),
{
    let before_allocator = pre.allc_4k_mp.spec_index(allocator_4k);
    let after_allocator = post.allc_4k_mp.spec_index(allocator_4k);
    let before_sets = Seq::new((NUM_CPUS + 1) as nat, |source: int| before_allocator.merge_2m_source_list(source as usize).view().to_set());
    let after_sets = Seq::new((NUM_CPUS + 1) as nat, |source: int| after_allocator.merge_2m_source_list(source as usize).view().to_set());
    let outside = |pointer: PagePtr| !Set::<PageIndex>::range(candidate.head, (candidate.head + 512) as usize).contains(spec_page_ptr2page_index(pointer));
    broadcast use Seq::to_set_ensures, merge_2m_commit_eof_implies_region_page_left_source;
    sequence_pointwise_filter_implies_union_fold_filter(before_sets, after_sets, outside);
}

pub proof fn merge_2m_commit_eof_implies_complete_head_removed(pre: KernelK, post: KernelK, thread: RwLockThreadPtr,
    allocator_4k: RwLockPageAllocatorPtr, allocator_2m: RwLockPageAllocatorPtr, candidate: Merge2mCandidate)
    requires
        pre.inv(),
        pre.allc_4k_mp.dom().contains(allocator_4k),
        pre.allc_2m_mp.dom().contains(allocator_2m),
        pre.thrd_mp.dom().contains(thread),
        candidate.wf(),
        candidate.sources.len() == 512,
        merge_2m_complete_heads(merge_2m_source_pages(pre.allc_4k_mp.spec_index(allocator_4k))).contains(candidate.head),
        page_index_2m_valid(candidate.head),
        forall|index: PageIndex| #![trigger pre.pg_arr.spec_index(index)] candidate.head <= index < candidate.head + 512 ==> {
            let source = candidate.sources.view().spec_index(index as int - candidate.head as int) as usize;
            &&& index_valid(NUM_PAGES, index)
            &&& pre.pg_arr.spec_index(index).view().view().state == PageState::Free4k { allc_ptr: Ghost(allocator_4k), state:
                if source < NUM_CPUS { FreePageAllocatorState::PerCpuCache { cpu_id: source } } else { FreePageAllocatorState::GlobalList } }
        },
        merge_2m_commit_eof_transition_framing(pre, post, thread, allocator_4k, allocator_2m, candidate),
    ensures
        merge_2m_complete_heads(merge_2m_source_pages(post.allc_4k_mp.spec_index(allocator_4k)))
            == merge_2m_complete_heads(merge_2m_source_pages(pre.allc_4k_mp.spec_index(allocator_4k))).remove(candidate.head),
        merge_2m_complete_heads(merge_2m_source_pages(post.allc_4k_mp.spec_index(allocator_4k))).len() + 1
            == merge_2m_complete_heads(merge_2m_source_pages(pre.allc_4k_mp.spec_index(allocator_4k))).len(),
{
    merge_2m_commit_eof_implies_source_region_removed(pre, post, thread, allocator_4k, allocator_2m, candidate);
    let before = merge_2m_source_pages(pre.allc_4k_mp.spec_index(allocator_4k));
    let after = merge_2m_source_pages(post.allc_4k_mp.spec_index(allocator_4k));
    page_index_roundtrip();
    assert_sets_equal!(merge_2m_complete_heads(after), merge_2m_complete_heads(before).remove(candidate.head), head => {
        if head != candidate.head && (merge_2m_complete_heads(after).contains(head) || merge_2m_complete_heads(before).contains(head)) {
            assert(head + 512 <= candidate.head || candidate.head + 512 <= head) by {
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(head as int, 512);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(candidate.head as int, 512);
            };
        }
    });
    vstd::set::lemma_set_remove_len(merge_2m_complete_heads(before), candidate.head);
}
}
