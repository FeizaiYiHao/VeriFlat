use vstd::prelude::*;
use vstd::assert_maps_equal_internal;
use vstd::simple_pptr::*;
use crate::define::*;
use super::*;
verus! {
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(T)]
pub struct LockedMap<K, T, ROT, GhostT, const HAS_KILL_STATE: bool, I = SpinWord> {
    map: Tracked<Map<K, LockObjPerm<T, ROT, GhostT, HAS_KILL_STATE, I>>>,
}

impl<T, ROT, GhostT, const HAS_KILL_STATE: bool, I> LockedMap<usize, T, ROT, GhostT, HAS_KILL_STATE, I> {
    pub fn new_empty() -> (ret: Self)
        ensures
            ret.perms_wf(),
            ret.dom() =~= Set::<usize>::empty(),
    {
        Self { map: Tracked(Map::<usize, LockObjPerm<T, ROT, GhostT, HAS_KILL_STATE, I>>::tracked_empty()) }
    }

    pub closed spec fn view(&self) -> Map<usize, LockObjPerm<T, ROT, GhostT, HAS_KILL_STATE, I>> { self.map.view() }
    pub open spec fn dom(&self) -> Set<usize> { self.view().dom() }
    /// Every token is initialized and sits at its key's address.
    pub open spec fn perms_wf(&self) -> bool {
        &&& forall|key: usize|
            #![trigger self.view().spec_index(key).is_init()]
            #![trigger self.view().dom().contains(key)]
            self.view().dom().contains(key) ==> {
                &&& self.view().spec_index(key).is_init()
                &&& self.view().spec_index(key).addr() == key
            }
    }
    #[verifier::opaque]
    pub open spec fn spec_index(&self, key: usize) -> LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>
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

    #[verifier::opaque]
    pub open spec fn typed_lock_map_aligned(&self, held_locks: Map<usize, TypedHeldLock>, thread_id: LockThreadId) -> bool
        where
            T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait,
            ROT: LockOwnerIdTrait,
    {
        &&& (forall|key: usize|
            #![trigger held_locks.dom().contains(key)]
            held_locks.dom().contains(key) ==> {
                &&& self.dom().contains(key)
                &&& self.spec_index(key).locked_by_thread(thread_id)
            })
        &&& (forall|key: usize| #![trigger self.spec_index(key).locked_by_thread(thread_id)] self.dom().contains(key) && self.spec_index(key).locked_by_thread(thread_id) ==> held_locks.dom().contains(key))
        &&& (forall|key: usize|
            #![trigger held_locks.index(key).lock_id]
            held_locks.dom().contains(key) ==> held_locks.index(key).lock_id == LockId {
                ctn_owner: self.spec_index(key).container_depth(), prc_owner: self.spec_index(key).process_depth(),
                major: if self.spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { self.spec_index(key).view().current_lock_major() }, minor: ranked_lock_minor(self.spec_index(key).being_killed(), self.spec_index(key).view().lock_minor_prefix(), key) })
        &&& (forall|key: usize|
            #![trigger typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Read)]
            typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Read) ==> {
                &&& self.dom().contains(key)
                &&& self.spec_index(key).rlocked_by_thread(thread_id)
            })
        &&& (forall|key: usize|
            #![trigger self.spec_index(key).rlocked_by_thread(thread_id)]
            self.dom().contains(key) && self.spec_index(key).rlocked_by_thread(thread_id) ==> typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Read))
        &&& (forall|key: usize|
            #![trigger typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Write)]
            typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Write) ==> {
                &&& self.dom().contains(key)
                &&& self.spec_index(key).wlocked_by_thread(thread_id)
            })
        &&& (forall|key: usize|
            #![trigger self.spec_index(key).wlocked_by_thread(thread_id)]
            self.dom().contains(key) && self.spec_index(key).wlocked_by_thread(thread_id) ==> typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Write))
    }

    pub proof fn typed_lock_map_aligned_held_in_dom(&self, held_locks: Map<usize, TypedHeldLock>, thread_id: LockThreadId)
        where T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait,
        requires
            self.typed_lock_map_aligned(held_locks, thread_id),
        ensures
            forall|key: usize| #[trigger] held_locks.dom().contains(key) ==> self.dom().contains(key),
    { reveal(LockedMap::typed_lock_map_aligned); }

    pub proof fn typed_lock_map_aligned_locked_at(&self, held_locks: Map<usize, TypedHeldLock>, thread_id: LockThreadId, key: usize)
        where T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait,
        requires
            self.typed_lock_map_aligned(held_locks, thread_id),
        ensures
            self.dom().contains(key) && self.spec_index(key).locked_by_thread(thread_id) ==> held_locks.dom().contains(key),
            self.dom().contains(key) && self.spec_index(key).wlocked_by_thread(thread_id) ==> typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Write),
    { reveal(LockedMap::typed_lock_map_aligned); }

    pub proof fn typed_lock_map_aligned_write_at(&self, held_locks: Map<usize, TypedHeldLock>, thread_id: LockThreadId, key: usize)
        where T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait,
        requires
            self.typed_lock_map_aligned(held_locks, thread_id),
            typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Write),
        ensures
            self.dom().contains(key),
            self.spec_index(key).wlocked_by_thread(thread_id),
            self.perms_wf() ==> held_locks.index(key).lock_id == self.lock_id_by_key(key),
    { reveal(LockedMap::typed_lock_map_aligned); reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }

    pub proof fn typed_lock_map_aligned_read_at(&self, held_locks: Map<usize, TypedHeldLock>, thread_id: LockThreadId, key: usize)
        where T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait,
        requires
            self.typed_lock_map_aligned(held_locks, thread_id),
            typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Read),
        ensures
            self.dom().contains(key),
            self.spec_index(key).rlocked_by_thread(thread_id),
            self.perms_wf() ==> held_locks.index(key).lock_id == self.lock_id_by_key(key),
    { reveal(LockedMap::typed_lock_map_aligned); reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }

    pub fn take(&mut self, key: usize, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>) -> (ret: T)
        requires
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).wlocked_by(lctx),
            old(self).spec_index(key).is_init(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == lctx.thread_id(),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread() -> Write_lock_id,
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            take_ensures(old(self).spec_index(key), final(self).spec_index(key)),
            final(self).spec_index(key).wlocked_by(lctx),
            ret == old(self).spec_index(key).view(),
    {
        proof { reveal(LockedMap::spec_index); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);

        let ret = take(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), lock_perm);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        return ret;
    }

    pub fn put(&mut self, key: usize, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>, v: T)
        requires
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).wlocked_by(lctx),
            old(self).spec_index(key).is_init() == false,
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == lctx.thread_id(),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread() -> Write_lock_id,
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            put_ensures(old(self).spec_index(key), final(self).spec_index(key), v),
            final(self).spec_index(key).wlocked_by(lctx),
    {
        proof { reveal(LockedMap::spec_index); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);

        put(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), lock_perm, v);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
    }

    pub fn borrow<'a>(&'a self, key: usize, lock_perm: Tracked<&'a LockPerm>) -> (ret: &'a T)
        requires
            self.perms_wf(),
            self.dom().contains(key),
            self.spec_index(key).is_init(),
            lock_perm.view().state() is WriteLock ==> self.spec_index(key).write_lock_perm_match(lock_perm.view()),
            lock_perm.view().state() is ReadLock ==> self.spec_index(key).read_lock_perm_match(lock_perm.view()),
        ensures
            ret == self.spec_index(key).view(),
    {
        proof { reveal(LockedMap::spec_index); }
        let tracked perm = self.map.tracked_borrow(key);
        let ret = borrow(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), lock_perm);
        return ret;
    }

    pub fn borrow_typed<'a>(&'a self, key: usize, Ghost(held_locks): Ghost<Map<usize, TypedHeldLock>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&'a LockPerm>) -> (ret: &'a T)
        where
            T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait,
            ROT: LockOwnerIdTrait,
        requires
            self.perms_wf(),
            self.dom().contains(key),
            self.spec_index(key).is_init(),
            self.typed_lock_map_aligned(held_locks, lctx.thread_id()),
            lock_perm.view().thread_id() == lctx.thread_id(),
            lock_perm.view().state() is WriteLock ==> typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock ==> lock_perm.view().token() == self.spec_index(key).locking_thread()->Write_lock_id,
            lock_perm.view().state() is ReadLock ==> typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Read),
            lock_perm.view().state() is ReadLock ==> self.spec_index(key).locking_thread()->Read_reader_mp.contains_pair(lctx.thread_id(), lock_perm.view().token()),
        ensures
            ret == self.spec_index(key).view(),
            lock_perm.view().state() is WriteLock ==> self.spec_index(key).write_lock_perm_match(lock_perm.view()),
    {
        assert({
            &&& lock_perm.view().state() is WriteLock ==> self.spec_index(key).write_lock_perm_match(lock_perm.view())
            &&& lock_perm.view().state() is ReadLock ==> self.spec_index(key).read_lock_perm_match(lock_perm.view())
        }) by { reveal(LockedMap::typed_lock_map_aligned); };
        self.borrow(key, lock_perm)
    }

    pub fn borrow_mut<'a>(&'a mut self, key: usize, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&'a LockPerm>) -> (ret: &'a mut T)
        where
            T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait,
            ROT: LockOwnerIdTrait,
        requires
            old(self).dom().contains(key),
            old(self).view().spec_index(key).is_init(),
            old(self).view().spec_index(key).addr() == key,
            old(self).spec_index(key).wlocked_by(lctx),
            old(self).spec_index(key).is_init(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == lctx.thread_id(),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread()->Write_lock_id,
        ensures
            old(self).perms_wf() ==> final(self).perms_wf(),
            final(self).dom() == old(self).dom(),
            forall|k: usize| #![trigger final(self).view().spec_index(k)] #![trigger old(self).view().spec_index(k)] old(self).dom().contains(k) && k != key ==> final(self).spec_index(k) == old(self).spec_index(k),
            // Lock state of `key`'s lock cell is preserved.
            final(self).spec_index(key).is_init(),
            final(self).spec_index(key).wlocked_by(lctx),
            final(self).spec_index(key).view_lock() == old(self).spec_index(key).view_lock(),
            final(self).spec_index(key).view_rodata() == old(self).spec_index(key).view_rodata(),
            final(self).spec_index(key).view_ghost() == old(self).spec_index(key).view_ghost(),
            final(self).spec_index(key).locking_thread() == old(self).spec_index(key).locking_thread(),
            final(self).spec_index(key).being_killed() == old(self).spec_index(key).being_killed(),
            final(self).spec_index(key).killer_info() == old(self).spec_index(key).killer_info(),
            final(self).spec_index(key).control() == old(self).spec_index(key).control(),
            // The `&mut T` linkage.
            *ret == old(self).spec_index(key).view(),
            final(self).spec_index(key).view() == *final(ret),
            final(self).lock_id_by_key(key) == (LockId {
                ctn_owner: final(self).spec_index(key).container_depth(), prc_owner: final(self).spec_index(key).process_depth(),
                major: if final(self).spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { final(self).spec_index(key).view().current_lock_major() },
                minor: ranked_lock_minor(final(self).spec_index(key).being_killed(), final(self).spec_index(key).view().lock_minor_prefix(), key) }),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] old(self).dom().contains(k) && k != key ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked perm = self.map.borrow_mut().tracked_borrow_mut(key);
        let ret = borrow_mut(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(perm), Tracked(lctx), lock_perm);
        return ret;
    }

    pub fn borrow_mut_typed<'a>(&'a mut self, key: usize, Ghost(held_locks): Ghost<Map<usize, TypedHeldLock>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&'a LockPerm>) -> (ret: &'a mut T)
        where
            T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait,
            ROT: LockOwnerIdTrait,
        requires
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).typed_lock_map_aligned(held_locks, lctx.thread_id()),
            old(self).spec_index(key).is_init(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == lctx.thread_id(),
            typed_lock_map_contains_mode(held_locks, key, TypedLockMode::Write),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread()->Write_lock_id,
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).spec_index(key).is_init(),
            final(self).spec_index(key).wlocked_by(lctx),
            final(self).spec_index(key).write_lock_perm_match(lock_perm.view()),
            final(self).spec_index(key).view_lock() == old(self).spec_index(key).view_lock(),
            final(self).spec_index(key).view_rodata() == old(self).spec_index(key).view_rodata(),
            final(self).spec_index(key).view_ghost() == old(self).spec_index(key).view_ghost(),
            final(self).spec_index(key).locking_thread() == old(self).spec_index(key).locking_thread(),
            final(self).spec_index(key).being_killed() == old(self).spec_index(key).being_killed(),
            final(self).spec_index(key).killer_info() == old(self).spec_index(key).killer_info(),
            final(self).spec_index(key).control() == old(self).spec_index(key).control(),
            *ret == old(self).spec_index(key).view(),
            final(self).spec_index(key).view() == *final(ret),
            final(self).typed_lock_map_aligned(held_locks.insert(key, TypedHeldLock { lock_id: final(self).lock_id_by_key(key), mode: held_locks.index(key).mode }), lctx.thread_id()),
            held_locks.index(key).lock_id == old(self).lock_id_by_key(key),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key) ==> final(self).typed_lock_map_aligned(held_locks, lctx.thread_id()),
            old(self).spec_index(key).being_killed() || (final(self).spec_index(key).view().container_depth() == old(self).spec_index(key).view().container_depth()
                && final(self).spec_index(key).view().process_depth() == old(self).spec_index(key).view().process_depth()
                && final(self).spec_index(key).view().current_lock_major() == old(self).spec_index(key).view().current_lock_major()
                && final(self).spec_index(key).view().lock_minor_prefix() == old(self).spec_index(key).view().lock_minor_prefix()) ==> final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] old(self).dom().contains(k) && k != key ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); reveal(LockedMap::typed_lock_map_aligned); }
        self.borrow_mut(key, Tracked(lctx), lock_perm)
    }

    pub fn borrow_rodata(&self, key: usize) -> (ret: &ROT)
        requires
            self.dom().contains(key),
            self.view().spec_index(key).is_init(),
            self.view().spec_index(key).addr() == key,
        ensures
            ret == self.spec_index(key).view_rodata(),
    {
        proof { reveal(LockedMap::spec_index); }
        let tracked perm = self.map.tracked_borrow(key);
        let ret = borrow_rodata(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&perm));
        return ret;
    }

    pub proof fn update_ghost(tracked &mut self, key: usize, new_ghost: GhostT)
        where T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait,
        requires
            old(self).perms_wf(),
            old(self).dom().contains(key),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            update_ghost_ensures(old(self).spec_index(key), final(self).spec_index(key), new_ghost),
            forall|k: usize, thread_id: LockThreadId|
                #![trigger final(self).spec_index(k).locked_by_thread(thread_id)]
                old(self).dom().contains(k) ==> final(self).spec_index(k).locked_by_thread(thread_id) == old(self).spec_index(k).locked_by_thread(thread_id),
            forall|k: usize, thread_id: LockThreadId|
                #![trigger final(self).spec_index(k).rlocked_by_thread(thread_id)]
                old(self).dom().contains(k) ==> final(self).spec_index(k).rlocked_by_thread(thread_id) == old(self).spec_index(k).rlocked_by_thread(thread_id),
            forall|k: usize, thread_id: LockThreadId|
                #![trigger final(self).spec_index(k).wlocked_by_thread(thread_id)]
                old(self).dom().contains(k) ==> final(self).spec_index(k).wlocked_by_thread(thread_id) == old(self).spec_index(k).wlocked_by_thread(thread_id),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] old(self).dom().contains(k) ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
    {
        reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key);
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        update_ghost(&mut perm, new_ghost);
        self.map.borrow_mut().tracked_insert(key, perm);
    }
}

impl<T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait, GhostT, const KILL_STATE: bool, I> LockedMap<usize, T, ROT, GhostT, KILL_STATE, I> {
    #[verifier::opaque]
    pub open spec fn lock_id_by_key(&self, key: usize) -> LockId
        recommends
            self.dom().contains(key)
    {
        self.view().spec_index(key).lock_id()
    }

    pub proof fn perms_wf_implies_lock_id_by_key_at(&self, key: usize)
        requires
            self.perms_wf(),
            self.dom().contains(key),
        ensures
            self.lock_id_by_key(key) == (LockId { ctn_owner: self.spec_index(key).container_depth(), prc_owner: self.spec_index(key).process_depth(),
                major: if self.spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { self.spec_index(key).view().current_lock_major() }, minor: ranked_lock_minor(self.spec_index(key).being_killed(), self.spec_index(key).view().lock_minor_prefix(), key) }),
    { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }

    /// Publish an initialized entry while the calling thread holds its write lock.
    /// The caller provides the `LockObjPerm<T>` (from a retype operation)
    /// and the entry is already write-locked; read-only and ghost witnesses are
    /// projected from that permission. No lctx registration is done here (the
    /// caller handles lock registration via the retype primitive).
    pub fn insert_with_perm(&mut self, key: usize, Tracked(perm): Tracked<LockObjPerm<T, ROT, GhostT, KILL_STATE, I>>, Tracked(lctx): Tracked<&LocalContext>)
        requires
            old(self).dom().contains(key) == false,
            perm.is_init(),
            perm.addr() == key,
            perm.value().is_init(),
            perm.value().view().inv(),
            perm.value().being_killed() == false,
            perm.value().wlocked_by(lctx),
        ensures
            old(self).perms_wf() ==> final(self).perms_wf(),
            final(self).dom() =~= old(self).dom().insert(key),
            final(self).view().spec_index(key).is_init(),
            final(self).view().spec_index(key).addr() == key,
            forall|k: usize| #![auto] old(self).dom().contains(k) ==> final(self).spec_index(k) == old(self).spec_index(k),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] old(self).dom().contains(k) ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
            final(self).dom().contains(key),
            final(self).spec_index(key).is_init(),
            final(self).spec_index(key).view() == perm.value().view(),
            final(self).spec_index(key).view_rodata() == perm.value().view_rodata(),
            final(self).spec_index(key).view_ghost() == perm.value().view_ghost(),
            final(self).spec_index(key).control() == perm.value().control(),
            final(self).spec_index(key).locking_thread() == perm.value().locking_thread(),
            final(self).lock_id_by_key(key) == (LockId { ctn_owner: perm.value().container_depth(), prc_owner: perm.value().process_depth(), major: perm.value().view().current_lock_major(), minor: ranked_lock_minor(perm.value().being_killed(), perm.value().view().lock_minor_prefix(), key) }),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); self.map.borrow_mut().tracked_insert(key, perm); }
    }

    /// Detach the entry under the calling thread's write lock and return its permission for retirement.
    /// No lctx change is done here (the caller handles lock retirement via the retire primitive).
    pub fn remove_with_perm(&mut self, key: usize, Tracked(lctx): Tracked<&LocalContext>) -> (ret: Tracked<LockObjPerm<T, ROT, GhostT, KILL_STATE, I>>)
        requires
            old(self).dom().contains(key),
            old(self).spec_index(key).wlocked_by(lctx),
        ensures
            old(self).perms_wf() ==> final(self).perms_wf() && ret.view().is_init() && ret.view().addr() == key,
            final(self).dom() =~= old(self).dom().remove(key),
            forall|k: usize| #![trigger final(self).spec_index(k)] final(self).dom().contains(k) ==> final(self).spec_index(k) == old(self).spec_index(k),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] final(self).dom().contains(k) ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
            ret.view().value() == old(self).spec_index(key),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked perm = self.map.borrow_mut().tracked_remove(key);
        Tracked(perm)
    }
}

impl<T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait, GhostT, I: SpinLockInner> LockedMap<usize, T, ROT, GhostT, NO_KILL_STATE, I> {
    pub fn wlock(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, obj_id: Ghost<KernelObjId>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).perms_wf(),
            old(self).dom().contains(key),
            wlock_requires(old(self).spec_index(key), old(lctx)),
            old(lctx).lock_id_acyclic(old(self).lock_id_by_key(key)),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            wlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(self).lock_id_by_key(key), final(lctx), ret.view()),
            lock_ensures(old(lctx), final(lctx), old(self).lock_id_by_key(key), obj_id.view()),
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic) && !(old(self).spec_index(key).view_rodata().process_source() is Dynamic)
                ==> final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] old(self).dom().contains(k) && k != key ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
            final(self).lock_id_by_key(key) == (LockId {
                ctn_owner: final(self).spec_index(key).container_depth(), prc_owner: final(self).spec_index(key).process_depth(),
                major: if final(self).spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { final(self).spec_index(key).view().current_lock_major() },
                minor: ranked_lock_minor(final(self).spec_index(key).being_killed(), final(self).spec_index(key).view().lock_minor_prefix(), key) }),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let ret = wlock(&PPtr::<LockCell<T, ROT, GhostT, NO_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        return ret;
    }

    pub fn wunlock(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>, obj_id: Ghost<KernelObjId>)
        requires
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).wlocked_by(old(lctx)),
            old(self).spec_index(key).inv(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread() -> Write_lock_id,
            old(lctx).lock_entry_contains(old(self).lock_id_by_key(key), obj_id.view()),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).spec_index(key).locking_thread() is None,
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            wunlock_ensures(old(self).spec_index(key), final(self).spec_index(key)),
            unlock_ensures(old(lctx), final(lctx), obj_id.view(), old(self).lock_id_by_key(key)),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        assert(old(self).view().spec_index(key).is_init() && perm.addr() == key) by { vstd::assert_maps_equal!(old(self).view(), self.view().insert(key, perm)); };
        let ret = wunlock(&PPtr::<LockCell<T, ROT, GhostT, NO_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), lock_perm, obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        return ret;
    }
}

impl<T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait, GhostT, I: RwLockInner> LockedMap<usize, T, ROT, GhostT, NO_KILL_STATE, I> {
    pub fn rlock(&mut self, cpu_id: CpuId, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, obj_id: Ghost<KernelObjId>) -> (ret: Tracked<LockPerm>)
        requires
            cpu_id == old(lctx).cpu_id(),
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            wlock_requires(old(self).spec_index(key), old(lctx)),
            old(lctx).lock_id_acyclic(old(self).lock_id_by_key(key)),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            rlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(self).lock_id_by_key(key), final(lctx), ret.view()),
            rlock_lctx_ensures(old(lctx), final(lctx), old(self).lock_id_by_key(key), obj_id.view()),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] old(self).dom().contains(k) && k != key ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
            final(self).lock_id_by_key(key) == (LockId {
                ctn_owner: final(self).spec_index(key).container_depth(), prc_owner: final(self).spec_index(key).process_depth(),
                major: if final(self).spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { final(self).spec_index(key).view().current_lock_major() },
                minor: ranked_lock_minor(final(self).spec_index(key).being_killed(), final(self).spec_index(key).view().lock_minor_prefix(), key) }),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let ret = rlock(&PPtr::<LockCell<T, ROT, GhostT, NO_KILL_STATE, I>>::from_usize(key), cpu_id, Tracked(&mut perm), Tracked(lctx), obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        return ret;
    }

    pub fn runlock(&mut self, cpu_id: CpuId, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>, obj_id: Ghost<KernelObjId>)
        requires
            cpu_id == old(lctx).cpu_id(),
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).rlocked_by(old(lctx)),
            old(self).spec_index(key).inv(),
            lock_perm.view().state() is ReadLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            old(self).spec_index(key).read_lock_perm_match(&lock_perm.view()),
            old(lctx).lock_entry_contains(old(self).lock_id_by_key(key), obj_id.view()),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            runlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(lctx).thread_id()),
            unlock_ensures(old(lctx), final(lctx), obj_id.view(), old(self).lock_id_by_key(key)),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        assert(old(self).view().spec_index(key).is_init() && perm.addr() == key) by { vstd::assert_maps_equal!(old(self).view(), self.view().insert(key, perm)); };
        runlock(&PPtr::<LockCell<T, ROT, GhostT, NO_KILL_STATE, I>>::from_usize(key), cpu_id, Tracked(&mut perm), Tracked(lctx), lock_perm, obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
    }

    /// Turn this thread's write lock on `key` into its read lock; the held entry keeps its ordering id.
    pub fn downgrade(&mut self, cpu_id: CpuId, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>, obj_id: Ghost<KernelObjId>) -> (ret: Tracked<LockPerm>)
        requires
            cpu_id == old(lctx).cpu_id(),
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).wlocked_by(old(lctx)),
            old(self).spec_index(key).inv(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread()->Write_lock_id,
            old(lctx).lock_entry_contains(old(self).lock_id_by_key(key), obj_id.view()),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            final(self).lock_id_by_key(key) == (LockId {
                ctn_owner: final(self).spec_index(key).container_depth(), prc_owner: final(self).spec_index(key).process_depth(),
                major: if final(self).spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { final(self).spec_index(key).view().current_lock_major() },
                minor: ranked_lock_minor(final(self).spec_index(key).being_killed(), final(self).spec_index(key).view().lock_minor_prefix(), key) }),
            downgrade_ensures(old(self).spec_index(key), final(self).spec_index(key), final(lctx), lock_perm.view(), ret.view()),
            downgrade_lctx_ensures(old(lctx), final(lctx), old(self).lock_id_by_key(key), obj_id.view()),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        assert(old(self).view().spec_index(key).is_init() && perm.addr() == key) by { vstd::assert_maps_equal!(old(self).view(), self.view().insert(key, perm)); };
        let ret = downgrade(&PPtr::<LockCell<T, ROT, GhostT, NO_KILL_STATE, I>>::from_usize(key), cpu_id, Tracked(&mut perm), Tracked(lctx), lock_perm, obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        ret
    }
}

impl<T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait, GhostT, I: RwLockInner> LockedMap<usize, T, ROT, GhostT, HAS_KILL_STATE, I> {
    pub fn rlock(&mut self, cpu_id: CpuId, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, obj_id: Ghost<KernelObjId>) -> (ret: Tracked<LockPerm>)
        requires
            cpu_id == old(lctx).cpu_id(),
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            !old(self).spec_index(key).being_killed(),
            wlock_requires(old(self).spec_index(key), old(lctx)),
            old(lctx).lock_id_acyclic(old(self).lock_id_by_key(key)),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            rlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(self).lock_id_by_key(key), final(lctx), ret.view()),
            rlock_lctx_ensures(old(lctx), final(lctx), old(self).lock_id_by_key(key), obj_id.view()),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            final(self).lock_id_by_key(key) == (LockId {
                ctn_owner: final(self).spec_index(key).container_depth(), prc_owner: final(self).spec_index(key).process_depth(),
                major: if final(self).spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { final(self).spec_index(key).view().current_lock_major() },
                minor: ranked_lock_minor(final(self).spec_index(key).being_killed(), final(self).spec_index(key).view().lock_minor_prefix(), key) }),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let ret = has_kill_state_rlock(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), cpu_id, Tracked(&mut perm), Tracked(lctx), obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        return ret;
    }

    pub fn runlock(&mut self, cpu_id: CpuId, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>, obj_id: Ghost<KernelObjId>)
        requires
            cpu_id == old(lctx).cpu_id(),
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).rlocked_by(old(lctx)),
            old(self).spec_index(key).inv(),
            lock_perm.view().state() is ReadLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            old(self).spec_index(key).read_lock_perm_match(&lock_perm.view()),
            old(lctx).lock_entry_contains(old(self).lock_id_by_key(key), obj_id.view()),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            runlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(lctx).thread_id()),
            unlock_ensures(old(lctx), final(lctx), obj_id.view(), old(self).lock_id_by_key(key)),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        assert(old(self).view().spec_index(key).is_init() && perm.addr() == key) by { vstd::assert_maps_equal!(old(self).view(), self.view().insert(key, perm)); };
        has_kill_state_runlock(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), cpu_id, Tracked(&mut perm), Tracked(lctx), lock_perm, obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
    }

    /// Read-lock `key` in this cpu's reader slot unless it is marked; a marked object returns `None` and nothing changes.
    pub fn rlock_unless_killed(&mut self, cpu_id: CpuId, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, obj_id: Ghost<KernelObjId>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            cpu_id == old(lctx).cpu_id(),
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            wlock_requires(old(self).spec_index(key), old(lctx)),
            !old(self).spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(self).lock_id_by_key(key)),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            final(self).lock_id_by_key(key) == (LockId {
                ctn_owner: final(self).spec_index(key).container_depth(), prc_owner: final(self).spec_index(key).process_depth(),
                major: if final(self).spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { final(self).spec_index(key).view().current_lock_major() },
                minor: ranked_lock_minor(final(self).spec_index(key).being_killed(), final(self).spec_index(key).view().lock_minor_prefix(), key) }),
            ret is None ==> {
                &&& old(self).spec_index(key).being_killed()
                &&& final(self).spec_index(key) == old(self).spec_index(key)
                &&& *final(lctx) == *old(lctx)
            },
            ret is Some ==> {
                &&& !old(self).spec_index(key).being_killed()
                &&& rlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(self).lock_id_by_key(key), final(lctx), ret->Some_0.view())
                &&& rlock_lctx_ensures(old(lctx), final(lctx), old(self).lock_id_by_key(key), obj_id.view())
            },
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let ret = has_kill_state_rlock_unless_killed(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), cpu_id, Tracked(&mut perm), Tracked(lctx), obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        ret
    }
}

impl<T: LockInvTrait + LockMajorTrait + LockOwnerIdTrait, ROT: LockOwnerIdTrait, GhostT, I: KillableLockInner> LockedMap<usize, T, ROT, GhostT, HAS_KILL_STATE, I> {
    pub fn wlock_unless_killed(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, obj_id: Ghost<KernelObjId>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            wlock_requires(old(self).spec_index(key), old(lctx)),
            !old(self).spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(self).lock_id_by_key(key)),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            // A (possibly failed) lock attempt never changes the calling
            // thread's identity (see free `wlock_unless_killed`).
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            final(self).lock_id_by_key(key) == (LockId {
                ctn_owner: final(self).spec_index(key).container_depth(), prc_owner: final(self).spec_index(key).process_depth(),
                major: if final(self).spec_index(key).being_killed() { KILLED_LOCK_MAJOR } else { final(self).spec_index(key).view().current_lock_major() },
                minor: ranked_lock_minor(final(self).spec_index(key).being_killed(), final(self).spec_index(key).view().lock_minor_prefix(), key) }),
            ret is None ==> {
                &&& old(self).spec_index(key).being_killed() == true
                &&& old(self).spec_index(key) == final(self).spec_index(key)
                &&& *final(lctx) == *old(lctx)
            },
            ret is Some ==> {
                &&& old(self).spec_index(key).being_killed() == false
                &&& wlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(self).lock_id_by_key(key), final(lctx), ret.unwrap().view())
                &&& lock_ensures(old(lctx), final(lctx), old(self).lock_id_by_key(key), obj_id.view())
            },
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let ret = wlock_unless_killed(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        return ret;
    }

    /// Write-lock `key` and mark it for its killer. On success the ledger holds the entry under the pre-mark id; the
    /// caller moves it to the sunk id that a marked object reports.
    pub fn try_wlock_and_mark_kill(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, obj_id: Ghost<KernelObjId>, Ghost(killer_info): Ghost<KillerInfo>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            wlock_requires(old(self).spec_index(key), old(lctx)),
            !old(self).spec_index(key).being_killed() ==> old(lctx).lock_id_acyclic(old(self).lock_id_by_key(key)),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            ret is None ==> {
                &&& old(self).spec_index(key).being_killed()
                &&& final(self).spec_index(key) == old(self).spec_index(key)
                &&& *final(lctx) == *old(lctx)
            },
            ret is Some ==> {
                &&& !old(self).spec_index(key).being_killed()
                &&& !old(self).spec_index(key).locked()
                &&& final(self).spec_index(key).being_killed()
                &&& final(self).spec_index(key).killer_info() == Some(killer_info)
                &&& final(self).spec_index(key).locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: ret.unwrap().view().token() }
                &&& final(self).spec_index(key).inv()
                &&& final(self).spec_index(key).view() == old(self).spec_index(key).view()
                &&& final(self).spec_index(key).view_rodata() == old(self).spec_index(key).view_rodata()
                &&& final(self).spec_index(key).view_ghost() == old(self).spec_index(key).view_ghost()
                &&& final(self).lock_id_by_key(key) == (LockId { ctn_owner: LockOwnerId::Min, prc_owner: LockOwnerId::Min, major: KILLED_LOCK_MAJOR, minor: seq![key] })
                &&& ret.unwrap().view().state() is WriteLock
                &&& ret.unwrap().view().thread_id() == final(lctx).thread_id()
                &&& final(lctx).lock_phase() is Release
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), obj_id.view(), TypedHeldLock { lock_id: old(self).lock_id_by_key(key), mode: TypedLockMode::Write })
            },
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let (marked, ret) = try_wlock_and_mark_kill(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), obj_id, Ghost(killer_info));
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        if marked { ret } else { None }
    }

    /// Mark `key`, which this thread write-holds, for its killer. The ledger keeps the entry under the pre-mark id; the
    /// caller moves it to the sunk id that a marked object reports.
    pub fn mark_kill(&mut self, key: usize, Tracked(lctx): Tracked<&LocalContext>, Ghost(killer_info): Ghost<KillerInfo>)
        requires
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).wlocked_by(lctx),
            !old(self).spec_index(key).being_killed(),
            lctx.lock_phase() is Release,
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).spec_index(key).being_killed(),
            final(self).spec_index(key).locking_thread() == old(self).spec_index(key).locking_thread(),
            final(self).spec_index(key).is_init() == old(self).spec_index(key).is_init(),
            final(self).spec_index(key).view() == old(self).spec_index(key).view(),
            final(self).spec_index(key).view_rodata() == old(self).spec_index(key).view_rodata(),
            final(self).spec_index(key).view_ghost() == old(self).spec_index(key).view_ghost(),
            final(self).lock_id_by_key(key) == (LockId { ctn_owner: LockOwnerId::Min, prc_owner: LockOwnerId::Min, major: KILLED_LOCK_MAJOR, minor: seq![key] }),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        mark_kill(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), Ghost(killer_info));
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
    }

    pub fn wunlock(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>, obj_id: Ghost<KernelObjId>)
        requires
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            !(old(self).spec_index(key).view_rodata().process_source() is Dynamic),
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).wlocked_by(old(lctx)),
            old(self).spec_index(key).inv(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread() -> Write_lock_id,
            old(lctx).lock_entry_contains(old(self).lock_id_by_key(key), obj_id.view()),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(self).spec_index(key).locking_thread() is None,
            old(self).spec_index(key).being_killed() == final(self).spec_index(key).being_killed(),
            final(self).lock_id_by_key(key) == old(self).lock_id_by_key(key),
            forall|k: usize| #![trigger old(self).lock_id_by_key(k)] #![trigger final(self).lock_id_by_key(k)] old(self).dom().contains(k) && k != key ==> final(self).lock_id_by_key(k) == old(self).lock_id_by_key(k),
            wunlock_ensures(old(self).spec_index(key), final(self).spec_index(key)),
            unlock_ensures(old(lctx), final(lctx), obj_id.view(), old(self).lock_id_by_key(key)),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        assert(old(self).view().spec_index(key).is_init() && perm.addr() == key) by { vstd::assert_maps_equal!(old(self).view(), self.view().insert(key, perm)); };
        let ret = has_kill_state_wunlock(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), lock_perm, obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        return ret;
    }

    /// Dynamic write acquisition of `key` for the concrete owner `requested`; on success the entry reports the candidate
    /// id, which is also the one registered in the typed held-lock map.
    pub fn dynamic_wlock(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_id: Ghost<LockId>, obj_id: Ghost<KernelObjId>,
        requested: LockOwnerId) -> (ret: DynamicWLockResult)
        requires
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).view_rodata().process_source() is Dynamic,
            !(old(self).spec_index(key).view_rodata().container_source() is Dynamic),
            wlock_requires(old(self).spec_index(key), old(lctx)),
            !old(self).spec_index(key).being_killed() ==> {
                &&& lock_id.view() == (LockId {
                    ctn_owner: old(self).spec_index(key).container_depth(), prc_owner: requested, major: old(self).spec_index(key).view().current_lock_major(),
                    minor: ranked_lock_minor(old(self).spec_index(key).being_killed(), old(self).spec_index(key).view().lock_minor_prefix(), key),
                })
                &&& old(lctx).lock_id_acyclic(lock_id.view())
            },
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            dynamic_wlock_ensures(old(self).spec_index(key), final(self).spec_index(key), old(lctx), final(lctx), lock_id.view(), obj_id.view(), requested, ret),
            ret is Acquired ==> final(self).lock_id_by_key(key) == lock_id.view(),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let ret = dynamic_wlock(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), lock_id, obj_id, requested);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        ret
    }

    /// Release this thread's live dynamic write acquisition of `key` as the first release of the caller's section; the typed
    /// held-lock map loses the entry under the id it was acquired with.
    pub fn dynamic_wunlock(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>, obj_id: Ghost<KernelObjId>)
        requires
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).view_rodata().process_source() is Dynamic,
            !old(self).spec_index(key).being_killed(),
            old(self).spec_index(key).wlocked_by(old(lctx)),
            old(lctx).lock_phase() is Acquire,
            old(self).spec_index(key).inv(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).spec_index(key).locking_thread()->Write_lock_id,
            old(lctx).lock_entry_contains(old(self).lock_id_by_key(key), obj_id.view()),
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            dynamic_wunlock_ensures(old(self).spec_index(key), final(self).spec_index(key)),
            unlock_ensures(old(lctx), final(lctx), obj_id.view(), old(self).lock_id_by_key(key)),
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        assert(old(self).view().spec_index(key).is_init() && perm.addr() == key) by { vstd::assert_maps_equal!(old(self).view(), self.view().insert(key, perm)); };
        dynamic_wunlock(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), lock_perm, Ghost(old(self).lock_id_by_key(key)), obj_id);
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
    }

    /// `try_wlock_and_mark_kill` of a dynamic `key` for the killer owner `Min`. On success the ledger holds the entry
    /// under the candidate id; the caller moves it to the sunk id that a marked object reports.
    pub fn try_wlock_dynamic_and_mark_kill(&mut self, key: usize, Tracked(lctx): Tracked<&mut LocalContext>, lock_id: Ghost<LockId>, obj_id: Ghost<KernelObjId>,
        Ghost(requested): Ghost<LockOwnerId>, Ghost(killer_info): Ghost<KillerInfo>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            requested == LockOwnerId::Min,
            old(self).perms_wf(),
            old(self).dom().contains(key),
            old(self).spec_index(key).view_rodata().process_source() is Dynamic,
            wlock_requires(old(self).spec_index(key), old(lctx)),
            !old(self).spec_index(key).being_killed() ==> {
                &&& lock_id.view() == (LockId {
                    ctn_owner: old(self).spec_index(key).container_depth(), prc_owner: requested, major: old(self).spec_index(key).view().current_lock_major(),
                    minor: ranked_lock_minor(old(self).spec_index(key).being_killed(), old(self).spec_index(key).view().lock_minor_prefix(), key),
                })
                &&& old(lctx).lock_id_acyclic(lock_id.view())
            },
        ensures
            final(self).perms_wf(),
            final(self).unchanged_except(old(self), key),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            ret is None ==> {
                &&& old(self).spec_index(key).being_killed()
                &&& final(self).spec_index(key) == old(self).spec_index(key)
                &&& *final(lctx) == *old(lctx)
            },
            ret is Some ==> {
                &&& !old(self).spec_index(key).being_killed()
                &&& !old(self).spec_index(key).locked()
                &&& final(self).spec_index(key).being_killed()
                &&& final(self).spec_index(key).killer_info() == Some(killer_info)
                &&& final(self).spec_index(key).locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: ret.unwrap().view().token() }
                &&& final(self).spec_index(key).inv()
                &&& final(self).spec_index(key).view() == old(self).spec_index(key).view()
                &&& final(self).spec_index(key).view_rodata() == old(self).spec_index(key).view_rodata()
                &&& final(self).spec_index(key).view_ghost() == old(self).spec_index(key).view_ghost()
                &&& final(self).lock_id_by_key(key) == (LockId { ctn_owner: LockOwnerId::Min, prc_owner: LockOwnerId::Min, major: KILLED_LOCK_MAJOR, minor: seq![key] })
                &&& ret.unwrap().view().state() is WriteLock
                &&& ret.unwrap().view().thread_id() == final(lctx).thread_id()
                &&& final(lctx).lock_phase() is Release
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), obj_id.view(), TypedHeldLock { lock_id: lock_id.view(), mode: TypedLockMode::Write })
            },
    {
        proof { reveal(LockedMap::spec_index); reveal(LockedMap::lock_id_by_key); }
        let tracked mut perm = self.map.borrow_mut().tracked_remove(key);
        let (marked, ret) = try_wlock_dynamic_and_mark_kill(&PPtr::<LockCell<T, ROT, GhostT, HAS_KILL_STATE, I>>::from_usize(key), Tracked(&mut perm), Tracked(lctx), lock_id, obj_id,
            Ghost(requested), Ghost(killer_info));
        proof { self.map.borrow_mut().tracked_insert(key, perm); }
        if marked { ret } else { None }
    }
}
}
