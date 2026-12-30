// Module group: `remove_impl`, `unlink_interior_node_eof`, `push_pop_eof`, `cursor`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use super::*;
use vstd::prelude::*;
use vstd::simple_pptr::*;
use crate::*;

// ---- remove_impl.rs ----
verus! {
impl<T, const MAJOR: LockMajorId> LinkedList<T, MAJOR> {
    pub fn unlink_interior_node(&mut self, addr: usize) -> (ret: (usize, Tracked<PointsTo<Node<T>>>))
        requires
            old(self).wf(),
            old(self).dom().contains(addr),
            old(self).length != 0,
            old(self).head.unwrap() != addr,
            old(self).tail.unwrap() != addr,
        ensures
            ret.0 == addr,
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == old(self).map().spec_index(addr),
            final(self).wf(),
            final(self).dom() == old(self).dom().remove(addr),
            final(self).map() == old(self).map().remove(addr),
            final(self).length == old(self).length - 1,
            old(self).view().no_duplicates() ==> final(self).view() == old(self).view().remove_value(old(self).map().spec_index(addr)),
            final(self).ctn_depth == old(self).ctn_depth,
            final(self).lock_minor() == old(self).lock_minor(),
            final(self).minor == old(self).minor,
    {
        assert({
            &&& self.addr_list.view().contains(addr)
            &&& self.perms.view().spec_index(addr).is_init()
            &&& self.perms.view().spec_index(addr).addr() == addr
        }) by { reveal(LinkedList::wf_perms); };
        let ghost_index = Ghost(self.addr_list.view().index_of(addr));
        assert(self.addr_list.view().len() == self.length && 0 <= ghost_index.view() < self.length && self.addr_list.view().spec_index(ghost_index.view()) == addr) by { reveal(LinkedList::wf_addr_list); };
        assert(0 < ghost_index.view()) by { reveal(LinkedList::wf_head); };
        assert(ghost_index.view() + 1 < self.length) by { reveal(LinkedList::wf_tail); };
        assert(self.map().dom() == self.perms.view().dom() && self.map().spec_index(addr) == self.perms.view().spec_index(addr).value().view()) by { reveal(LinkedList::wf_map); };
        assert(self.value_list.view().len() == self.length && self.value_list.view().spec_index(ghost_index.view()) == self.map().spec_index(addr)) by { reveal(LinkedList::wf_value_list); };
        assert(self.perms.view().spec_index(addr).value().prev is Some && self.perms.view().spec_index(addr).value().prev.unwrap() == self.addr_list.view().spec_index(ghost_index.view() - 1)) by { reveal(LinkedList::wf_prev); };
        assert(self.perms.view().spec_index(addr).value().next is Some && self.perms.view().spec_index(addr).value().next.unwrap() == self.addr_list.view().spec_index(ghost_index.view() + 1)) by { reveal(LinkedList::wf_next); };
        assert(self.addr_list.view().spec_index(ghost_index.view() - 1) != addr && self.addr_list.view().spec_index(ghost_index.view() + 1) != addr
            && self.addr_list.view().spec_index(ghost_index.view() - 1) != self.addr_list.view().spec_index(ghost_index.view() + 1)) by { reveal(LinkedList::wf_addr_list); };
        assert(self.perms.view().dom().contains(self.addr_list.view().spec_index(ghost_index.view() - 1))
            && self.perms.view().dom().contains(self.addr_list.view().spec_index(ghost_index.view() + 1))
            && self.perms.view().spec_index(self.addr_list.view().spec_index(ghost_index.view() - 1)).is_init()
            && self.perms.view().spec_index(self.addr_list.view().spec_index(ghost_index.view() - 1)).addr() == self.addr_list.view().spec_index(ghost_index.view() - 1)
            && self.perms.view().spec_index(self.addr_list.view().spec_index(ghost_index.view() + 1)).is_init()
            && self.perms.view().spec_index(self.addr_list.view().spec_index(ghost_index.view() + 1)).addr() == self.addr_list.view().spec_index(ghost_index.view() + 1)) by { reveal(LinkedList::wf_perms); };

        let tracked old_perm = self.perms.borrow_mut().tracked_remove(addr);
        let old_node: &Node<T> = PPtr::<Node<T>>::from_usize(addr).borrow(Tracked(&old_perm));
        let prev = old_node.prev.unwrap();
        let next = old_node.next.unwrap();

        let mut prev_perm = Tracked(self.perms.borrow_mut().tracked_remove(prev));
        let mut next_perm = Tracked(self.perms.borrow_mut().tracked_remove(next));
        node_update_next::<T>(prev, &mut prev_perm, Some(next));
        node_update_prev::<T>(next, &mut next_perm, Some(prev));

        proof { self.perms.borrow_mut().tracked_insert(prev, prev_perm.get()); self.perms.borrow_mut().tracked_insert(next, next_perm.get()); }
        self.addr_list = Ghost(self.addr_list.view().subrange(0, ghost_index.view()).add(self.addr_list.view().subrange(ghost_index.view() + 1, self.length as int)));
        self.value_list = Ghost(self.value_list.view().subrange(0, ghost_index.view()).add(self.value_list.view().subrange(ghost_index.view() + 1, self.length as int)));
        self.map = Ghost(self.map.view().remove(addr));
        self.length = self.length - 1;

        proof {
            Self::unlink_interior_node_eof_lists(*old(self), *self, addr, ghost_index.view(), prev, next);
            Self::unlink_interior_node_eof_prev(*old(self), *self, addr, ghost_index.view(), prev, next);
            Self::unlink_interior_node_eof_next(*old(self), *self, addr, ghost_index.view(), prev, next);
        }
        assert(old(self).view().no_duplicates() ==> self.view() == old(self).view().remove_value(old(self).map().spec_index(addr))) by { seq_remove_at_index_implies_contains_and_index_shift::<T>(); };

        (addr, Tracked(old_perm))
    }

    pub fn remove(&mut self, addr: usize) -> (ret: (usize, Tracked<PointsTo<Node<T>>>))
        requires
            old(self).wf(),
            old(self).dom().contains(addr),
        ensures
            ret.0 == addr,
            ret.1.view().is_init(),
            ret.1.view().addr() == ret.0,
            ret.1.view().value().view() == old(self).map().spec_index(addr),
            final(self).wf(),
            final(self).dom() == old(self).dom().remove(addr),
            final(self).map() == old(self).map().remove(addr),
            final(self).length == old(self).length - 1,
            final(self).view() == old(self).view().remove_value(old(self).map().spec_index(addr)),
            final(self).ctn_depth == old(self).ctn_depth,
            final(self).lock_minor() == old(self).lock_minor(),
            final(self).minor == old(self).minor,
    {
        assert({
            &&& self.length != 0
            &&& self.head is Some
            &&& self.tail is Some
            &&& self.addr_list.view().len() == self.length
            &&& self.addr_list.view().no_duplicates()
            &&& self.view().len() == self.length
            &&& self.view().no_duplicates()
            &&& self.perms.view().dom().contains(addr)
            &&& self.perms.view().spec_index(addr).is_init()
            &&& self.perms.view().spec_index(addr).addr() == addr
            &&& self.map().dom().contains(addr)
            &&& self.map().spec_index(addr) == self.perms.view().spec_index(addr).value().view()
        }) by { reveal(LinkedList::wf_perms); reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_value_list); reveal(LinkedList::wf_head); reveal(LinkedList::wf_tail); reveal(LinkedList::wf_map); reveal(LinkedList::value_list_unique); };
        if self.length == 1 {
            assert({
                &&& self.head.unwrap() == addr
                &&& self.view().spec_index(0) == self.map().spec_index(addr)
            }) by { reveal(LinkedList::wf_perms); reveal(LinkedList::wf_value_list); reveal(LinkedList::wf_head); };
            let ret = self.pop_head();
            assert(self.view() == old(self).view().remove_value(old(self).map().spec_index(addr))) by { seq_skip_one_implies_contains_and_index_shift::<T>(); };
            return ret;
        } else if self.head.unwrap() == addr {
            let ret = self.pop_head();
            assert(self.view() == old(self).view().remove_value(old(self).map().spec_index(addr))) by { seq_skip_one_implies_contains_and_index_shift::<T>(); };
            return ret;
        } else if self.tail.unwrap() == addr {
            assert({
                &&& self.addr_list.view().spec_index(self.length - 1) == addr
                &&& self.perms.view().spec_index(addr).value().prev is Some
                &&& self.perms.view().spec_index(addr).value().prev.unwrap() == self.addr_list.view().spec_index(self.length - 2)
                &&& self.perms.view().dom().contains(self.addr_list.view().spec_index(self.length - 2))
                &&& self.perms.view().spec_index(self.addr_list.view().spec_index(self.length - 2)).is_init()
                &&& self.perms.view().spec_index(self.addr_list.view().spec_index(self.length - 2)).addr() == self.addr_list.view().spec_index(self.length - 2)
                &&& self.value_list.view().len() == self.length
                &&& self.value_list.view().spec_index(self.length - 1) == self.map().spec_index(addr)
            }) by { reveal(LinkedList::wf_perms); reveal(LinkedList::wf_value_list); reveal(LinkedList::wf_tail); reveal(LinkedList::wf_prev); };

            let old_tail_addr = addr;
            let tracked old_tail_perm = self.perms.borrow_mut().tracked_remove(old_tail_addr);
            let old_tail: &Node<T> = PPtr::<Node<T>>::from_usize(old_tail_addr).borrow(Tracked(&old_tail_perm));
            let new_tail_addr = old_tail.prev.unwrap();
            self.tail = Some(new_tail_addr);
            let mut new_tail_perm = Tracked(self.perms.borrow_mut().tracked_remove(new_tail_addr));
            node_update_next::<T>(new_tail_addr, &mut new_tail_perm, None);
            proof { self.perms.borrow_mut().tracked_insert(new_tail_addr, new_tail_perm.get()); }
            self.addr_list = Ghost(self.addr_list.view().subrange(0, self.length as int - 1).add(self.addr_list.view().subrange(self.length as int, self.length as int)));
            self.value_list = Ghost(self.value_list.view().subrange(0, self.length as int - 1).add(self.value_list.view().subrange(self.length as int, self.length as int)));
            self.map = Ghost(self.map.view().remove(old_tail_addr));
            self.length = self.length - 1;

            assert(self.wf()) by {
                seq_remove_at_index_implies_contains_and_index_shift::<usize>();
                reveal(LinkedList::wf_perms);
                reveal(LinkedList::wf_addr_list);
                reveal(LinkedList::wf_value_list);
                reveal(LinkedList::wf_head);
                reveal(LinkedList::wf_tail);
                reveal(LinkedList::wf_prev);
                reveal(LinkedList::wf_next);
                reveal(LinkedList::wf_map);
                reveal(LinkedList::value_list_unique);
            };
            assert(self.view() == old(self).view().remove_value(old(self).map().spec_index(addr))) by { seq_remove_at_index_implies_contains_and_index_shift::<T>(); };
            return (addr, Tracked(old_tail_perm));
        } else {
            return self.unlink_interior_node(addr);
        }
    }
}
} // verus!

// ---- unlink_interior_node_eof.rs ----
verus! {
impl<T, const MAJOR: LockMajorId> LinkedList<T, MAJOR> {
    /// EOF closure of `unlink_interior_node`: membership, list, endpoint, map, and uniqueness leaves.
    pub(super) proof fn unlink_interior_node_eof_lists(pre: Self, post: Self, addr: usize, idx: int, prev: usize, next: usize)
        requires
            pre.wf(),
            pre.dom().contains(addr),
            0 < idx,
            idx + 1 < pre.length,
            pre.addr_list.view().len() == pre.length,
            pre.value_list.view().len() == pre.length,
            pre.addr_list.view().spec_index(idx) == addr,
            prev == pre.addr_list.view().spec_index(idx - 1),
            next == pre.addr_list.view().spec_index(idx + 1),
            prev != addr && next != addr && prev != next,
            pre.perms.view().dom().contains(prev) && pre.perms.view().dom().contains(next),
            post == (Self { perms: post.perms, addr_list: post.addr_list, value_list: post.value_list, map: post.map, length: post.length, ..pre }),
            post.length == pre.length - 1,
            post.addr_list.view() == pre.addr_list.view().subrange(0, idx).add(pre.addr_list.view().subrange(idx + 1, pre.length as int)),
            post.value_list.view() == pre.value_list.view().subrange(0, idx).add(pre.value_list.view().subrange(idx + 1, pre.length as int)),
            post.map.view() == pre.map.view().remove(addr),
            post.perms.view() =~= pre.perms.view().remove(addr).insert(prev, post.perms.view().spec_index(prev)).insert(next, post.perms.view().spec_index(next)),
            post.perms.view().spec_index(prev).is_init() && post.perms.view().spec_index(prev).addr() == prev,
            post.perms.view().spec_index(prev).value().view() == pre.perms.view().spec_index(prev).value().view(),
            post.perms.view().spec_index(prev).value().prev == pre.perms.view().spec_index(prev).value().prev,
            post.perms.view().spec_index(prev).value().next == Some(next),
            post.perms.view().spec_index(next).is_init() && post.perms.view().spec_index(next).addr() == next,
            post.perms.view().spec_index(next).value().view() == pre.perms.view().spec_index(next).value().view(),
            post.perms.view().spec_index(next).value().prev == Some(prev),
            post.perms.view().spec_index(next).value().next == pre.perms.view().spec_index(next).value().next,
        ensures
            post.wf_perms(),
            post.wf_addr_list(),
            post.wf_value_list(),
            post.wf_head(),
            post.wf_tail(),
            post.wf_map(),
            post.value_list_unique(),
    {
        assert(post.wf_perms()) by { seq_remove_at_index_implies_contains_and_index_shift::<usize>(); reveal(LinkedList::wf_perms); reveal(LinkedList::wf_addr_list); };
        assert(post.wf_addr_list()) by { reveal(LinkedList::wf_addr_list); };
        assert(post.wf_value_list()) by { reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_value_list); };
        assert(post.wf_head()) by { reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_head); };
        assert(post.wf_tail()) by { reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_tail); };
        assert(post.map().dom() =~= post.perms.view().dom()) by { reveal(LinkedList::wf_map); };
        assert(post.wf_map()) by { reveal(LinkedList::wf_map); };
        assert(post.value_list_unique()) by { reveal(LinkedList::value_list_unique); pre.value_list.view().remove_ensures(idx); };
    }

    /// EOF closure of `unlink_interior_node`: backward links.
    pub(super) proof fn unlink_interior_node_eof_prev(pre: Self, post: Self, addr: usize, idx: int, prev: usize, next: usize)
        requires
            pre.wf(),
            pre.dom().contains(addr),
            0 < idx,
            idx + 1 < pre.length,
            pre.addr_list.view().spec_index(idx) == addr,
            prev == pre.addr_list.view().spec_index(idx - 1),
            next == pre.addr_list.view().spec_index(idx + 1),
            post == (Self { perms: post.perms, addr_list: post.addr_list, value_list: post.value_list, map: post.map, length: post.length, ..pre }),
            post.length == pre.length - 1,
            post.addr_list.view() == pre.addr_list.view().subrange(0, idx).add(pre.addr_list.view().subrange(idx + 1, pre.length as int)),
            post.value_list.view() == pre.value_list.view().subrange(0, idx).add(pre.value_list.view().subrange(idx + 1, pre.length as int)),
            post.map.view() == pre.map.view().remove(addr),
            post.perms.view() =~= pre.perms.view().remove(addr).insert(prev, post.perms.view().spec_index(prev)).insert(next, post.perms.view().spec_index(next)),
            post.perms.view().spec_index(prev).is_init() && post.perms.view().spec_index(prev).addr() == prev,
            post.perms.view().spec_index(prev).value().view() == pre.perms.view().spec_index(prev).value().view(),
            post.perms.view().spec_index(prev).value().prev == pre.perms.view().spec_index(prev).value().prev,
            post.perms.view().spec_index(prev).value().next == Some(next),
            post.perms.view().spec_index(next).is_init() && post.perms.view().spec_index(next).addr() == next,
            post.perms.view().spec_index(next).value().view() == pre.perms.view().spec_index(next).value().view(),
            post.perms.view().spec_index(next).value().prev == Some(prev),
            post.perms.view().spec_index(next).value().next == pre.perms.view().spec_index(next).value().next,
        ensures
            post.wf_prev(),
    {
        assert(post.wf_prev()) by { reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_prev); };
    }

    /// EOF closure of `unlink_interior_node`: forward links.
    pub(super) proof fn unlink_interior_node_eof_next(pre: Self, post: Self, addr: usize, idx: int, prev: usize, next: usize)
        requires
            pre.wf(),
            pre.dom().contains(addr),
            0 < idx,
            idx + 1 < pre.length,
            pre.addr_list.view().spec_index(idx) == addr,
            prev == pre.addr_list.view().spec_index(idx - 1),
            next == pre.addr_list.view().spec_index(idx + 1),
            post == (Self { perms: post.perms, addr_list: post.addr_list, value_list: post.value_list, map: post.map, length: post.length, ..pre }),
            post.length == pre.length - 1,
            post.addr_list.view() == pre.addr_list.view().subrange(0, idx).add(pre.addr_list.view().subrange(idx + 1, pre.length as int)),
            post.value_list.view() == pre.value_list.view().subrange(0, idx).add(pre.value_list.view().subrange(idx + 1, pre.length as int)),
            post.map.view() == pre.map.view().remove(addr),
            post.perms.view() =~= pre.perms.view().remove(addr).insert(prev, post.perms.view().spec_index(prev)).insert(next, post.perms.view().spec_index(next)),
            post.perms.view().spec_index(prev).is_init() && post.perms.view().spec_index(prev).addr() == prev,
            post.perms.view().spec_index(prev).value().view() == pre.perms.view().spec_index(prev).value().view(),
            post.perms.view().spec_index(prev).value().prev == pre.perms.view().spec_index(prev).value().prev,
            post.perms.view().spec_index(prev).value().next == Some(next),
            post.perms.view().spec_index(next).is_init() && post.perms.view().spec_index(next).addr() == next,
            post.perms.view().spec_index(next).value().view() == pre.perms.view().spec_index(next).value().view(),
            post.perms.view().spec_index(next).value().prev == Some(prev),
            post.perms.view().spec_index(next).value().next == pre.perms.view().spec_index(next).value().next,
        ensures
            post.wf_next(),
    {
        assert(post.wf_next()) by { reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_next); };
    }
}
} // verus!

// ---- push_pop_eof.rs ----
verus! {
impl<T, const MAJOR: LockMajorId> LinkedList<T, MAJOR> {
    /// EOF closure of `push_head` on a non-empty list: the permission, list, head, tail and map leaves.
    proof fn push_head_eof_lists(pre: Self, post: Self, addr: usize, old_head: usize)
        requires
            pre.wf(),
            pre.length != 0,
            pre.length != usize::MAX,
            pre.head == Some(old_head),
            !pre.dom().contains(addr),
            !pre.view().contains(post.perms.view().spec_index(addr).value().view()),
            post == (Self { perms: post.perms, addr_list: post.addr_list, value_list: post.value_list, length: post.length, head: post.head, map: post.map, ..pre }),
            post.length == pre.length + 1,
            post.head == Some(addr),
            post.addr_list.view() == pre.addr_list.view().insert(0, addr),
            post.value_list.view() == pre.value_list.view().insert(0, post.perms.view().spec_index(addr).value().view()),
            post.map.view() == pre.map.view().insert(addr, post.perms.view().spec_index(addr).value().view()),
            post.perms.view() == pre.perms.view().remove(old_head).insert(old_head, post.perms.view().spec_index(old_head)).insert(addr, post.perms.view().spec_index(addr)),
            post.perms.view().spec_index(addr).is_init() && post.perms.view().spec_index(addr).addr() == addr,
            post.perms.view().spec_index(addr).value().prev is None,
            post.perms.view().spec_index(addr).value().next == Some(old_head),
            post.perms.view().spec_index(old_head).is_init() && post.perms.view().spec_index(old_head).addr() == old_head,
            post.perms.view().spec_index(old_head).value().view() == pre.perms.view().spec_index(old_head).value().view(),
            post.perms.view().spec_index(old_head).value().prev == Some(addr),
            post.perms.view().spec_index(old_head).value().next == pre.perms.view().spec_index(old_head).value().next,
        ensures
            post.wf_perms(),
            post.wf_addr_list(),
            post.wf_value_list(),
            post.wf_head(),
            post.wf_tail(),
            post.wf_map(),
    {
        reveal(LinkedList::wf_perms); reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_value_list); reveal(LinkedList::wf_head); reveal(LinkedList::wf_map);
        seq_insert_head_implies_contains::<usize>(); seq_insert_head_implies_contains::<T>(); seq_insert_head_absent_implies_no_duplicates_and_index_of_zero::<usize>();
        assert({
            &&& !pre.addr_list.view().contains(addr)
            &&& post.addr_list.view().spec_index(post.length - 1) == post.tail.unwrap()
            &&& post.perms.view().spec_index(post.tail.unwrap()).value().next is None
        }) by { reveal(LinkedList::wf_tail); };
        reveal(LinkedList::wf_tail);
    }

    /// EOF closure of `push_head` on a non-empty list: the link and uniqueness leaves.
    proof fn push_head_eof_links(pre: Self, post: Self, addr: usize, old_head: usize)
        requires
            pre.wf(),
            pre.length != 0,
            pre.length != usize::MAX,
            pre.head == Some(old_head),
            !pre.dom().contains(addr),
            !pre.view().contains(post.perms.view().spec_index(addr).value().view()),
            post == (Self { perms: post.perms, addr_list: post.addr_list, value_list: post.value_list, length: post.length, head: post.head, map: post.map, ..pre }),
            post.length == pre.length + 1,
            post.head == Some(addr),
            post.addr_list.view() == pre.addr_list.view().insert(0, addr),
            post.value_list.view() == pre.value_list.view().insert(0, post.perms.view().spec_index(addr).value().view()),
            post.map.view() == pre.map.view().insert(addr, post.perms.view().spec_index(addr).value().view()),
            post.perms.view() == pre.perms.view().remove(old_head).insert(old_head, post.perms.view().spec_index(old_head)).insert(addr, post.perms.view().spec_index(addr)),
            post.perms.view().spec_index(addr).is_init() && post.perms.view().spec_index(addr).addr() == addr,
            post.perms.view().spec_index(addr).value().prev is None,
            post.perms.view().spec_index(addr).value().next == Some(old_head),
            post.perms.view().spec_index(old_head).is_init() && post.perms.view().spec_index(old_head).addr() == old_head,
            post.perms.view().spec_index(old_head).value().view() == pre.perms.view().spec_index(old_head).value().view(),
            post.perms.view().spec_index(old_head).value().prev == Some(addr),
            post.perms.view().spec_index(old_head).value().next == pre.perms.view().spec_index(old_head).value().next,
        ensures
            post.wf_prev(),
            post.wf_next(),
            post.value_list_unique(),
    {
        reveal(LinkedList::wf_perms); reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_value_list); reveal(LinkedList::wf_head); reveal(LinkedList::wf_map);
        seq_insert_head_implies_contains::<usize>(); seq_insert_head_implies_contains::<T>(); seq_insert_head_absent_implies_no_duplicates_and_index_of_zero::<usize>();
        assert({
            &&& !pre.addr_list.view().contains(addr)
            &&& post.addr_list.view().spec_index(post.length - 1) == post.tail.unwrap()
            &&& post.perms.view().spec_index(post.tail.unwrap()).value().next is None
        }) by { reveal(LinkedList::wf_tail); };
        reveal(LinkedList::wf_tail); reveal(LinkedList::wf_prev); reveal(LinkedList::wf_next); reveal(LinkedList::value_list_unique);
    }

    /// EOF closure of `push_head` on a non-empty list: node `addr` became the head, linked in front of `old_head`.
    pub(super) proof fn push_head_eof_wf(pre: Self, post: Self, addr: usize, old_head: usize)
        requires
            pre.wf(),
            pre.length != 0,
            pre.length != usize::MAX,
            pre.head == Some(old_head),
            !pre.dom().contains(addr),
            !pre.view().contains(post.perms.view().spec_index(addr).value().view()),
            post == (Self { perms: post.perms, addr_list: post.addr_list, value_list: post.value_list, length: post.length, head: post.head, map: post.map, ..pre }),
            post.length == pre.length + 1,
            post.head == Some(addr),
            post.addr_list.view() == pre.addr_list.view().insert(0, addr),
            post.value_list.view() == pre.value_list.view().insert(0, post.perms.view().spec_index(addr).value().view()),
            post.map.view() == pre.map.view().insert(addr, post.perms.view().spec_index(addr).value().view()),
            post.perms.view() == pre.perms.view().remove(old_head).insert(old_head, post.perms.view().spec_index(old_head)).insert(addr, post.perms.view().spec_index(addr)),
            post.perms.view().spec_index(addr).is_init() && post.perms.view().spec_index(addr).addr() == addr,
            post.perms.view().spec_index(addr).value().prev is None,
            post.perms.view().spec_index(addr).value().next == Some(old_head),
            post.perms.view().spec_index(old_head).is_init() && post.perms.view().spec_index(old_head).addr() == old_head,
            post.perms.view().spec_index(old_head).value().view() == pre.perms.view().spec_index(old_head).value().view(),
            post.perms.view().spec_index(old_head).value().prev == Some(addr),
            post.perms.view().spec_index(old_head).value().next == pre.perms.view().spec_index(old_head).value().next,
        ensures
            post.wf(),
    {
        Self::push_head_eof_lists(pre, post, addr, old_head);
        Self::push_head_eof_links(pre, post, addr, old_head);
    }

    /// EOF closure of `pop_head` on a list of at least two nodes: head `old_head` was unlinked and `new_head` lost its `prev`.
    pub(super) proof fn pop_head_eof_wf(pre: Self, post: Self, old_head: usize, new_head: usize)
        requires
            pre.wf(),
            pre.length != 0,
            pre.length != 1,
            pre.head == Some(old_head),
            pre.perms.view().spec_index(old_head).value().next == Some(new_head),
            post == (Self { perms: post.perms, addr_list: post.addr_list, value_list: post.value_list, length: post.length, head: post.head, map: post.map, ..pre }),
            post.length == pre.length - 1,
            post.head == Some(new_head),
            post.addr_list.view() == pre.addr_list.view().skip(1),
            post.value_list.view() == pre.value_list.view().skip(1),
            post.map.view() == pre.map.view().remove(old_head),
            post.perms.view() == pre.perms.view().remove(old_head).remove(new_head).insert(new_head, post.perms.view().spec_index(new_head)),
            post.perms.view().spec_index(new_head).is_init() && post.perms.view().spec_index(new_head).addr() == new_head,
            post.perms.view().spec_index(new_head).value().view() == pre.perms.view().spec_index(new_head).value().view(),
            post.perms.view().spec_index(new_head).value().prev is None,
            post.perms.view().spec_index(new_head).value().next == pre.perms.view().spec_index(new_head).value().next,
        ensures
            post.wf(),
    {
        reveal(LinkedList::wf_perms); reveal(LinkedList::wf_addr_list); reveal(LinkedList::wf_value_list); reveal(LinkedList::wf_head); reveal(LinkedList::wf_next); reveal(LinkedList::wf_map);
        seq_skip_one_implies_contains_and_index_shift::<usize>(); seq_skip_one_implies_contains_and_index_shift::<T>(); seq_skip_one_implies_index_of_minus_one::<usize>(); seq_skip_one_implies_index_of_minus_one::<T>();
        reveal(LinkedList::wf_tail); reveal(LinkedList::wf_prev); reveal(LinkedList::value_list_unique);
    }
}
} // verus!

// ---- cursor.rs ----
verus! {
impl<T, const MAJOR: LockMajorId> LinkedList<T, MAJOR> {
    pub fn cursor_head(&self) -> (ret: Option<usize>)
        requires
            self.wf(),
        ensures
            ret == self.head,
            ret is None <==> self.length == 0,
            ret is Some ==> self.dom().contains(ret.unwrap()),
            ret is Some ==> self.addr_list.view().spec_index(0) == ret.unwrap(),
            ret is Some ==> self.addr_list.view().index_of(ret.unwrap()) == 0,
    {
        proof {
            self.wf_implies_view_len_eq_len();
            if self.head is Some { self.wf_perms_at(self.head.unwrap()); }
            assert(self.head is Some ==> self.addr_list.view().index_of(self.head.unwrap()) == 0) by { seq_no_duplicates_implies_index_of_roundtrip::<usize>(); };
        }
        self.head
    }

    pub fn cursor_read(&self, addr: usize) -> (ret: (T, Option<usize>))
        where T: Copy
        requires
            self.wf(),
            self.dom().contains(addr),
        ensures
            ret.0 == self.map().spec_index(addr),
            self.view().contains(ret.0),
            self.view().to_set().contains(ret.0),
            self.view().skip(self.addr_list.view().index_of(addr)).to_set().contains(ret.0),
            0 <= self.addr_list.view().index_of(addr) < self.length,
            self.view().spec_index(self.addr_list.view().index_of(addr)) == ret.0,
            self.view().index_of(ret.0) == self.addr_list.view().index_of(addr),
            ret.1 == self.perms.view().spec_index(addr).value().next,
            ret.1 is Some ==> self.dom().contains(ret.1.unwrap()),
            ret.1 is None <==> self.addr_list.view().index_of(addr) + 1 == self.length,
            ret.1 is Some ==> ret.1.unwrap() == self.addr_list.view().spec_index(self.addr_list.view().index_of(addr) + 1),
            ret.1 is Some ==> self.view().spec_index(self.addr_list.view().index_of(addr) + 1) == self.map().spec_index(ret.1.unwrap()),
    {
        proof {
            self.view().to_set_ensures(); self.wf_implies_view_len_eq_len();
            self.wf_perms_at(addr);
            let index = self.addr_list.view().index_of(addr);
            self.wf_value_list_at(index);
            self.wf_map_at(addr);
            self.view().skip(index).to_set_ensures(); vstd::seq_lib::lemma_seq_skip_index(self.view(), index, 0);
            if index + 1 < self.length {
                self.wf_next_at(index);
                self.wf_perms_at(self.addr_list.view().spec_index(index + 1));
                self.wf_value_list_at(index + 1);
                self.wf_map_at(self.addr_list.view().spec_index(index + 1));
            }
        }
        let tracked perm = self.perms.borrow().tracked_borrow(addr);
        let node = PPtr::<Node<T>>::from_usize(addr).borrow(Tracked(perm));
        assert(self.view().index_of(node.value) == self.addr_list.view().index_of(addr)) by { seq_no_duplicates_implies_index_of_roundtrip::<T>(); };
        (node.value, node.next)
    }
}
}
