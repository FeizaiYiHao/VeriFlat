use vstd::prelude::*;
use vstd::simple_pptr::*;
use crate::define::*;
use super::*;
verus! {
/// Ownership of the nested locks of a map entry, the locks stored inside the entry itself: with `writer == None` every
/// nested lock is free; with `Some(t)` each one is free or write-held by `t`.
pub trait NestedMapMembership {
    spec fn nested_locks_free_or_write_held_by(&self, writer: Option<LockThreadId>) -> bool;
}

/// The lock in `state` is free or, when `writer` is `Some(t)`, write-held by `t`.
pub open spec fn lock_free_or_write_held_by(state: RwLockState, writer: Option<LockThreadId>) -> bool {
    state is None || (state is Write && writer == Some(state->Write_thread_id))
}

#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
pub struct UnLockedMap<K, T> {
    map: Tracked<Map<K, PointsTo<T>>>,
}

impl<T> UnLockedMap<usize, T> {
    pub fn new_empty() -> (ret: Self)
        ensures
            ret.perms_wf(),
            ret.dom() =~= Set::<usize>::empty(),
    {
        Self {
            map: Tracked(Map::<usize, PointsTo<T>>::tracked_empty()),
        }
    }

    pub closed spec fn view(&self) -> Map<usize, PointsTo<T>> { self.map.view() }
    pub open spec fn dom(&self) -> Set<usize> { self.view().dom() }
    /// Every token is initialized and sits at its key's address.
    pub open spec fn perms_wf(&self) -> bool {
        &&& forall|key: usize|
            #![trigger self.view().dom().contains(key)]
            self.view().dom().contains(key) ==> {
                &&& self.view().spec_index(key).is_init()
                &&& self.view().spec_index(key).addr() == key
            }
    }
    pub open spec fn spec_index(&self, key: usize) -> T
        recommends
            self.view().dom().contains(key),
    {
        self.view().spec_index(key).value()
    }
    pub open spec fn unchanged_except(&self, old: &Self, key: usize) -> bool {
        &&& old.dom() == self.dom()
        &&& self.dom().contains(key)
        &&& forall|k: usize| #![trigger self.spec_index(k)] #![trigger old.spec_index(k)] old.dom().contains(k) && k != key ==> self.spec_index(k) == old.spec_index(k)
    }

    pub fn insert_with_perm(&mut self, key: usize, Tracked(perm): Tracked<PointsTo<T>>)
        where T: NestedMapMembership,
        requires
            !old(self).dom().contains(key),
            perm.is_init(),
            perm.addr() == key,
            // A published entry carries no held nested lock.
            perm.value().nested_locks_free_or_write_held_by(None),
        ensures
            old(self).perms_wf() ==> final(self).perms_wf(),
            final(self).dom() =~= old(self).dom().insert(key),
            final(self).dom().contains(key),
            final(self).spec_index(key) == perm.value(),
            forall|old_key: usize| #![auto] old(self).dom().contains(old_key) ==> final(self).spec_index(old_key) == old(self).spec_index(old_key),
    {
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
    }

    /// Remove an entry together with its permission so that the caller can retire the object.
    pub fn remove_with_perm(&mut self, key: usize, Tracked(lctx): Tracked<&LocalContext>) -> (ret: Tracked<PointsTo<T>>)
        where T: NestedMapMembership,
        requires
            old(self).dom().contains(key),
            // No other thread holds a nested lock of the detached entry.
            old(self).spec_index(key).nested_locks_free_or_write_held_by(Some(lctx.thread_id())),
        ensures
            old(self).perms_wf() ==> final(self).perms_wf() && ret.view().is_init() && ret.view().addr() == key,
            final(self).dom() =~= old(self).dom().remove(key),
            forall|k: usize| #![trigger final(self).spec_index(k)] final(self).dom().contains(k) ==> final(self).spec_index(k) == old(self).spec_index(k),
            ret.view().value() == old(self).spec_index(key),
    {
        let tracked perm = self.map.borrow_mut().tracked_remove(key);
        Tracked(perm)
    }

    pub fn borrow<'a>(&'a self, key: usize) -> (ret: &'a T)
        requires
            self.perms_wf(),
            self.dom().contains(key),
        ensures
            *ret == self.spec_index(key),
    {
        let tracked perm = self.map.borrow().tracked_borrow(key);
        PPtr::<T>::from_usize(key).borrow(Tracked(perm))
    }

    /// Mutably borrow the token of `key`, for wrappers that reach the object only through its raw address; no `&mut T`
    /// is formed.
    pub(crate) fn borrow_perm_mut<'a>(&'a mut self, key: usize) -> (ret: Tracked<&'a mut PointsTo<T>>)
        requires
            old(self).dom().contains(key),
        ensures
            *ret.view() == old(self).view().spec_index(key),
            final(self).dom() == old(self).dom(),
            final(self).view() == old(self).view().insert(key, *final(ret.view())),
    {
        let tracked perm = self.map.borrow_mut().tracked_borrow_mut(key);
        Tracked(perm)
    }
}
}
