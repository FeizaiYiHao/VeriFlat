use super::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_sets_equal};
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::*;

verus! {
impl<const MAJOR: LockMajorId> LinkedList<usize, MAJOR> {
    pub proof fn take_sort_run_eof_implies_sorted_runs(pre: Self, post: Self, run: Self, count: usize, width: usize)
        requires
            Self::take_sort_run_eof_transition_framing(pre, post, run, count),
            Self::runs_sorted(pre.view(), width as int),
            count == if pre.length < width { pre.length } else { width },
            pre.view().len() == pre.length,
        ensures
            Self::values_sorted(run.view()),
            Self::runs_sorted(post.view(), width as int),
    {
        broadcast use lemma_basic_div, add_divisor_implies_quotient_plus_one;
    }

    pub proof fn append_sort_run_eof_implies_sorted_runs(pre: Self, input: Self, post: Self, remaining: Self, width: int)
        requires
            Self::append_sort_run_eof_transition_framing(pre, input, post, remaining),
            Self::runs_sorted(pre.view(), width),
            (pre.length as int) % width == 0,
            Self::values_sorted(input.view()),
            input.length <= width,
            pre.view().len() == pre.length,
            input.view().len() == input.length,
        ensures
            Self::runs_sorted(post.view(), width),
    {
        broadcast use lemma_div_by_multiple_is_strongly_ordered, lemma_div_is_ordered;
        lemma_fundamental_div_mod(pre.length as int, width); vstd::arithmetic::mul::lemma_mul_is_commutative(width, pre.length as int / width);
    }

    /// EOL closure of one `merge_sort_runs` step that moved the head of `left` to the tail of `ret`.
    pub proof fn merge_sort_runs_eol_left_step_implies_loop_framing(old_left: Self, old_right: Self, pre_ret: Self, pre_left: Self, right: Self, ret: Self, left: Self, addr: usize)
        requires
            Self::merge_sort_runs_eol_loop_framing(old_left, old_right, pre_ret, pre_left, right),
            pre_left.wf(),
            right.wf(),
            ret.wf(),
            left.wf(),
            pre_left.length > 0,
            right.length > 0 ==> pre_left.view().spec_index(0) <= right.view().spec_index(0),
            left.view() == pre_left.view().skip(1),
            left.length == pre_left.length - 1,
            left.dom() == pre_left.dom().remove(addr),
            left.map() == pre_left.map().remove(addr),
            pre_left.map().dom().contains(addr),
            pre_left.map().spec_index(addr) == pre_left.view().spec_index(0),
            ret.view() == pre_ret.view().push(pre_left.view().spec_index(0)),
            ret.length == pre_ret.length + 1,
            ret.dom() == pre_ret.dom().insert(addr),
            ret.map() == pre_ret.map().insert(addr, pre_left.view().spec_index(0)),
            !pre_ret.dom().contains(addr),
        ensures
            Self::merge_sort_runs_eol_loop_framing(old_left, old_right, ret, left, right),
    {
        broadcast use Seq::to_set_ensures;
        assert_maps_equal!(ret.map().union_prefer_right(left.map()).union_prefer_right(right.map()), old_left.map().union_prefer_right(old_right.map()));
        ret.wf_implies_view_len_eq_len(); left.wf_implies_view_len_eq_len(); right.wf_implies_view_len_eq_len(); pre_left.wf_implies_view_len_eq_len();
        seq_push_implies_contains::<usize>(); seq_skip_one_implies_contains_and_index_shift::<usize>();
        assert(ret.view().to_set().union(left.view().to_set()).union(right.view().to_set()) == old_left.view().to_set().union(old_right.view().to_set())) by {
            seq_push_implies_contains::<usize>(); seq_skip_one_implies_contains_and_index_shift::<usize>();
            assert_sets_equal!(ret.view().to_set().union(left.view().to_set()).union(right.view().to_set()), old_left.view().to_set().union(old_right.view().to_set()));
        }
    }

    /// EOL closure of one `merge_sort_runs` step that moved the head of `right` to the tail of `ret`.
    pub proof fn merge_sort_runs_eol_right_step_implies_loop_framing(old_left: Self, old_right: Self, pre_ret: Self, left: Self, pre_right: Self, ret: Self, right: Self, addr: usize)
        requires
            Self::merge_sort_runs_eol_loop_framing(old_left, old_right, pre_ret, left, pre_right),
            pre_right.wf(),
            left.wf(),
            ret.wf(),
            right.wf(),
            pre_right.length > 0,
            left.length > 0 ==> pre_right.view().spec_index(0) <= left.view().spec_index(0),
            right.view() == pre_right.view().skip(1),
            right.length == pre_right.length - 1,
            right.dom() == pre_right.dom().remove(addr),
            right.map() == pre_right.map().remove(addr),
            pre_right.map().dom().contains(addr),
            pre_right.map().spec_index(addr) == pre_right.view().spec_index(0),
            ret.view() == pre_ret.view().push(pre_right.view().spec_index(0)),
            ret.length == pre_ret.length + 1,
            ret.dom() == pre_ret.dom().insert(addr),
            ret.map() == pre_ret.map().insert(addr, pre_right.view().spec_index(0)),
            !pre_ret.dom().contains(addr),
        ensures
            Self::merge_sort_runs_eol_loop_framing(old_left, old_right, ret, left, right),
    {
        broadcast use Seq::to_set_ensures;
        assert_maps_equal!(ret.map().union_prefer_right(left.map()).union_prefer_right(right.map()), old_left.map().union_prefer_right(old_right.map()));
        ret.wf_implies_view_len_eq_len(); left.wf_implies_view_len_eq_len(); right.wf_implies_view_len_eq_len(); pre_right.wf_implies_view_len_eq_len();
        seq_push_implies_contains::<usize>(); seq_skip_one_implies_contains_and_index_shift::<usize>();
        assert(ret.view().to_set().union(left.view().to_set()).union(right.view().to_set()) == old_left.view().to_set().union(old_right.view().to_set())) by {
            seq_push_implies_contains::<usize>(); seq_skip_one_implies_contains_and_index_shift::<usize>();
            assert_sets_equal!(ret.view().to_set().union(left.view().to_set()).union(right.view().to_set()), old_left.view().to_set().union(old_right.view().to_set()));
        }
    }

    pub proof fn sort_page_ptrs_eof_implies_sorted_single_run(pre: Self, post: Self, width: int)
        requires
            Self::sort_page_ptrs_eof_transition_framing(pre, post, width),
            post.length <= width,
        ensures
            Self::values_sorted(post.view()),
    {
        broadcast use lemma_basic_div;
    }

    pub proof fn sort_page_ptrs_pass_empty_output_eof_implies_wf(list: &Self)
        requires
            list.perms.view().dom() == Set::<usize>::empty(),
            list.addr_list.view() == Seq::<usize>::empty(),
            list.value_list.view() == Seq::<usize>::empty(),
            list.map() == Map::<usize, usize>::empty(),
            list.length == 0,
            list.head is None,
            list.tail is None,
        ensures
            list.wf(),
    {
        reveal(LinkedList::wf_perms); reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_value_list);
        reveal(LinkedList::wf_head); reveal(LinkedList::wf_tail); reveal(LinkedList::wf_prev);
        reveal(LinkedList::wf_next); reveal(LinkedList::wf_map); reveal(LinkedList::value_list_unique);
    }
}
}
