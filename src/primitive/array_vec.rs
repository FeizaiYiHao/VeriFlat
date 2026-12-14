use vstd::prelude::*;
verus! {
use crate::*;

/// A preallocated vector.
pub struct ArrayVec<T, const N: usize> {
    pub data: Array<T, N>,
    pub len: usize,
}

impl<T: Copy, const N: usize> ArrayVec<T, N> {
    pub fn new_with_init_value(value: T) -> (ret: Self)
        requires
            0 <= N <= usize::MAX,
        ensures
            ret.wf(),
            ret.len() == 0,
            ret.capacity() == N,
            ret.view() == Seq::<T>::empty(),
            ret.data.view() == Seq::new(N as nat, |i: int| value),
    {
        Self { data: Array::new_with_init_value(value), len: 0 }
    }

    #[verifier(when_used_as_spec(spec_len))]
    pub fn len(&self) -> (ret: usize)
        requires
            self.wf(),
        ensures
            ret == self.len(),
    {
        self.len
    }

    pub open spec fn spec_len(&self) -> usize { self.len }

    #[verifier(when_used_as_spec(spec_capacity))]
    pub const fn capacity(&self) -> (ret: usize)
        ensures
            ret == self.spec_capacity(),
    {
        N
    }

    pub open spec fn spec_capacity(&self) -> usize { N }

    pub closed spec fn view(&self) -> Seq<T>
    {
        self.data.view().subrange(0, self.len as int)
    }

    pub open spec fn wf(&self) -> bool {
        &&& self.len() == self.view().len()
        &&& self.len() <= self.capacity()
        &&& self.data.wf()
    }

    pub open spec fn spec_index(&self, index: int) -> (ret: T) { self.view().spec_index(index) }

    pub fn get(&self, index: usize) -> (ret: &T)
        requires
            self.wf(),
            index < self.len(),
        ensures
            *ret == self.view().spec_index(index as int),
    {
        self.data.get(index)
    }

    pub fn push(&mut self, value: T)
        requires
            old(self).wf(),
            old(self).len() < old(self).capacity(),
        ensures
            final(self).wf(),
            final(self).view() =~= old(self).view().push(value),
            final(self).len() == old(self).len() + 1,
    {
        let index = self.len;
        self.data.set(index, value);
        self.len = self.len + 1;
    }

    pub fn pop(&mut self) -> (ret: T)
        requires
            old(self).wf(),
            old(self).len() > 0,
        ensures
            final(self).wf(),
            ret == old(self).view().last(),
            final(self).view() =~= old(self).view().drop_last(),
            final(self).len() == old(self).len() - 1,
    {
        self.len = self.len - 1;
        *self.data.get(self.len)
    }

    pub fn push_unique(&mut self, value: T)
        requires
            old(self).wf(),
            old(self).len() < old(self).capacity(),
            old(self).view().no_duplicates(),
            old(self).view().contains(value) == false,
        ensures
            final(self).wf(),
            final(self).view() =~= old(self).view().push(value),
            final(self).len() == old(self).len() + 1,
            final(self).view().no_duplicates(),
    {
        let index = self.len;
        self.data.set(index, value);
        self.len = self.len + 1;
    }

    pub fn set(&mut self, index: usize, value: T)
        requires
            old(self).wf(),
            index < old(self).len(),
        ensures
            final(self).wf(),
            final(self).view() =~= old(self).view().update(index as int, value),
    {
        self.data.set(index, value);
    }

    pub fn clear(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).len() == 0,
            final(self).view() == Seq::<T>::empty(),
            final(self).data == old(self).data,
    {
        self.len = 0;
    }
}
}
