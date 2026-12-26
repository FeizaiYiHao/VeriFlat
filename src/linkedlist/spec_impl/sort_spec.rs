use super::*;

verus! {
impl<const MAJOR: LockMajorId> LinkedList<usize, MAJOR> {
    pub open spec fn take_sort_run_eof_transition_framing(pre: Self, post: Self, run: Self, count: usize) -> bool {
        &&& run.length == count
        &&& post.length == pre.length - count
        &&& run.view() == pre.view().take(count as int)
        &&& post.view() == pre.view().skip(count as int)
        &&& run.view().len() == run.length
        &&& post.view().len() == post.length
        &&& run.dom().disjoint(post.dom())
        &&& run.dom().union(post.dom()) == pre.dom()
        &&& run.view().to_set().disjoint(post.view().to_set())
        &&& run.view().to_set().union(post.view().to_set()) == pre.view().to_set()
        &&& run.map().union_prefer_right(post.map()) == pre.map()
        &&& post.ctn_depth == pre.ctn_depth
        &&& post.minor == pre.minor
    }

    pub open spec fn append_sort_run_eof_transition_framing(pre: Self, input: Self, post: Self, remaining: Self) -> bool {
        &&& remaining.length == 0
        &&& remaining.dom() == Set::<usize>::empty()
        &&& remaining.map() == Map::<usize, usize>::empty()
        &&& post.length == pre.length + input.length
        &&& post.view() == pre.view().add(input.view())
        &&& post.view().len() == post.length
        &&& post.map() == pre.map().union_prefer_right(input.map())
        &&& post.dom() == pre.dom().union(input.dom())
        &&& post.view().to_set() == pre.view().to_set().union(input.view().to_set())
        &&& post.ctn_depth == pre.ctn_depth
        &&& post.minor == pre.minor
    }

    /// Loop state of `merge_sort_runs`: `ret`, `left` and `right` are sorted, pairwise disjoint in addresses and values, together hold
    /// exactly the entries of `old_left` and `old_right`, and the last value of `ret` is at most the heads of `left` and `right`.
    pub open spec fn merge_sort_runs_eol_loop_framing(old_left: Self, old_right: Self, ret: Self, left: Self, right: Self) -> bool {
        &&& Self::values_sorted(left.view())
        &&& Self::values_sorted(right.view())
        &&& Self::values_sorted(ret.view())
        &&& ret.length + left.length + right.length == old_left.length + old_right.length <= usize::MAX
        &&& left.view().len() == left.length
        &&& right.view().len() == right.length
        &&& ret.view().len() == ret.length
        &&& ret.dom().disjoint(left.dom())
        &&& ret.dom().disjoint(right.dom())
        &&& left.dom().disjoint(right.dom())
        &&& ret.view().to_set().disjoint(left.view().to_set())
        &&& ret.view().to_set().disjoint(right.view().to_set())
        &&& left.view().to_set().disjoint(right.view().to_set())
        &&& ret.map().union_prefer_right(left.map()).union_prefer_right(right.map()) == old_left.map().union_prefer_right(old_right.map())
        &&& ret.dom().union(left.dom()).union(right.dom()) == old_left.dom().union(old_right.dom())
        &&& ret.map().dom() == ret.dom()
        &&& left.map().dom() == left.dom()
        &&& right.map().dom() == right.dom()
        &&& ret.view().to_set().union(left.view().to_set()).union(right.view().to_set()) == old_left.view().to_set().union(old_right.view().to_set())
        &&& forall|value: usize| #![trigger ret.view().contains(value)] #![trigger left.view().contains(value)] #![trigger right.view().contains(value)]
            #![trigger old_left.view().contains(value)] #![trigger old_right.view().contains(value)]
            (ret.view().contains(value) || left.view().contains(value) || right.view().contains(value)) == (old_left.view().contains(value) || old_right.view().contains(value))
        &&& ret.length > 0 && left.length > 0 ==> ret.view().last() <= left.view().spec_index(0)
        &&& ret.length > 0 && right.length > 0 ==> ret.view().last() <= right.view().spec_index(0)
    }

    pub open spec fn sort_page_ptrs_eof_transition_framing(pre: Self, post: Self, width: int) -> bool {
        &&& post.length == pre.length
        &&& post.map() == pre.map()
        &&& post.dom() == pre.dom()
        &&& post.view().to_set() == pre.view().to_set()
        &&& post.ctn_depth == pre.ctn_depth
        &&& post.minor == pre.minor
        &&& post.view().len() == post.length
        &&& Self::runs_sorted(post.view(), width)
    }
}
}
