use vstd::prelude::*;
verus! {
use crate::*;
use vstd::set_lib::*;

/// A set of integers from 0 to N - 1. `off_set` is the subset of members marked off; for the owned cpus of a cpu
/// set, the cpus that are Off.
pub struct ArraySet<const N: usize> {
    pub data: Array<bool, N>,
    pub off: Array<bool, N>,
    pub len: usize,
    pub set: Ghost<Set<usize>>,
    pub off_set: Ghost<Set<usize>>,
}

impl<const N: usize> ArraySet<N> {
    pub fn new() -> (ret: Self)
        ensures
            ret.wf(),
            ret.view() == Set::<usize>::empty(),
            ret.off_view() == Set::<usize>::empty(),
    {
        let ret = Self { data: Array::new_with_init_value(false), off: Array::new_with_init_value(false), len: 0, set: Ghost(Set::<usize>::empty()), off_set: Ghost(Set::<usize>::empty()) };
        ret
    }

    pub closed spec fn view(&self) -> Set<usize> { self.set.view() }
    pub closed spec fn off_view(&self) -> Set<usize> { self.off_set.view() }

    pub fn contains(&self, v: usize) -> (ret: bool)
        requires
            self.wf(),
            0 <= v < N,
        ensures
            ret == self.view().contains(v),
    {
        *self.data.get(v)
    }

    pub fn is_off(&self, v: usize) -> (ret: bool)
        requires
            self.wf(),
            0 <= v < N,
        ensures
            ret == self.off_view().contains(v),
    {
        *self.off.get(v)
    }

    #[verifier(when_used_as_spec(spec_len))]
    pub fn len(&self) -> (ret: usize)
        requires
            self.wf(),
        ensures
            ret == self.set.view().len(),
    {
        self.len
    }

    pub closed spec fn spec_len(&self) -> usize { self.set.view().len() as usize }

    /// Members lie in 0..N, the arrays match the ghost sets, and off members are members.
    pub open spec fn wf(&self) -> bool {
        &&& self.elements_in_range()
        &&& self.internal_wf()
        &&& self.off_view().subset_of(self.view())
    }

    /// Every member lies in 0..N.
    pub open spec fn elements_in_range(&self) -> bool {
        &&& forall|i: usize|
            #![trigger self.view().contains(i)]
            self.view().contains(i)
                ==>
                0 <= i < N
    }

    /// `data` and `off` mark exactly the members of `set` and `off_set`, off members are members, and `len` counts
    /// `set`.
    pub closed spec fn internal_wf(&self) -> bool {
        &&& self.data.wf()
        &&& self.off.wf()
        &&& 0 <= self.len <= N
        // `data` marks exactly the members
        &&& forall|i: usize|
            #![trigger self.data.view().spec_index(i as int)]
            #![trigger self.set.view().contains(i)]
            0 <= i < N
                && self.data.view().spec_index(i as int)
                ==>
                self.set.view().contains(i)
        &&& forall|i: usize|
            #![trigger self.data.view().spec_index(i as int)]
            #![trigger self.set.view().contains(i)]
            self.set.view().contains(i)
                ==>
                0 <= i < N
                && self.data.view().spec_index(i as int)
        // `off` marks exactly the off members
        &&& forall|i: usize|
            #![trigger self.off.view().spec_index(i as int)]
            #![trigger self.off_set.view().contains(i)]
            0 <= i < N
                && self.off.view().spec_index(i as int)
                ==>
                self.off_set.view().contains(i)
        &&& forall|i: usize|
            #![trigger self.off.view().spec_index(i as int)]
            #![trigger self.off_set.view().contains(i)]
            self.off_set.view().contains(i)
                ==>
                0 <= i < N
                && self.off.view().spec_index(i as int)
        &&& self.off_set.view().subset_of(self.set.view())
        &&& self.len == self.set.view().len()
    }

    pub fn insert(&mut self, v: usize)
        requires
            old(self).wf(),
            old(self).view().contains(v) == false,
            0 <= v < N,
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().insert(v),
            final(self).off_view() == old(self).off_view(),
    {
        proof { Self::missing_element_below_bound_implies_set_len_lt_bound(self.set.view(), v, N); }

        self.data.set(v, true);
        self.off.set(v, false);
        self.set = Ghost(self.set.view().insert(v));
        self.len = self.len + 1;
    }

    pub fn insert_off(&mut self, v: usize)
        requires
            old(self).wf(),
            old(self).view().contains(v) == false,
            0 <= v < N,
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().insert(v),
            final(self).off_view() == old(self).off_view().insert(v),
            final(self).data.view() == old(self).data.view().update(v as int, true),
            final(self).off.view() == old(self).off.view().update(v as int, true),
            final(self).len as int == old(self).len as int + 1,
    {
        proof { Self::missing_element_below_bound_implies_set_len_lt_bound(self.set.view(), v, N); }
        self.data.set(v, true);
        self.off.set(v, true);
        self.set = Ghost(self.set.view().insert(v));
        self.off_set = Ghost(self.off_set.view().insert(v));
        self.len = self.len + 1;
    }

    pub fn remove(&mut self, v: usize)
        requires
            old(self).wf(),
            old(self).view().contains(v) == true,
        ensures
            final(self).wf(),
            final(self).view() == old(self).view().remove(v),
            final(self).off_view() == old(self).off_view().remove(v),
            final(self).data.view() == old(self).data.view().update(v as int, false),
            final(self).off.view() == old(self).off.view().update(v as int, false),
            final(self).len as int == old(self).len as int - 1,
    {
        self.data.set(v, false);
        self.off.set(v, false);
        self.len = self.len - 1;
        self.set = Ghost(self.set.view().remove(v));
        self.off_set = Ghost(self.off_set.view().remove(v));
    }

    pub fn mark_off(&mut self, v: usize)
        requires
            old(self).wf(),
            old(self).view().contains(v),
            !old(self).off_view().contains(v),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            final(self).off_view() == old(self).off_view().insert(v),
    {
        self.off.set(v, true);
        self.off_set = Ghost(self.off_set.view().insert(v));
    }

    pub fn mark_on(&mut self, v: usize)
        requires
            old(self).wf(),
            old(self).off_view().contains(v),
        ensures
            final(self).wf(),
            final(self).view() == old(self).view(),
            final(self).off_view() == old(self).off_view().remove(v),
    {
        self.off.set(v, false);
        self.off_set = Ghost(self.off_set.view().remove(v));
    }

    proof fn elements_below_bound_implies_set_len_le_bound(s: Set<usize>, m: usize)
        requires
            forall|i: usize| #[trigger] s.contains(i) ==> 0 <= i < m,
        ensures
            s.len() <= m,
    {
        lemma_len_subset(s, Set::<usize>::range(0, m));
    }

    proof fn missing_element_below_bound_implies_set_len_lt_bound(s: Set<usize>, v: usize, n: usize)
        requires
            forall|i: usize| #[trigger] s.contains(i) ==> 0 <= i < n,
            0 <= v < n,
            !s.contains(v),
            n > 0,
        ensures
            s.len() < n,
    {
        Self::elements_below_bound_implies_set_len_le_bound(s.insert(v), n);
    }
}
}
