use vstd::prelude::*;
verus! {
use crate::*;
use vstd::simple_pptr::*;

/// TCB: retire a write-locked endpoint object and reclaim its 4k page as raw memory.
///
/// This is the inverse of the `retype_page_perm_to_rwlock` MINT. The object has
/// already left `edp_mp`, the caller exclusively write-holds its lock in the
/// release phase, and its waiter queue is empty, so it owns no thread node and
/// no thread can reach or wait on the lock. The held lock disappears from `lctx`
/// with the object.
#[verifier::external_body]
pub fn retype_endpoint_rwlock_to_4k_page_perm(
    edp_ptr: RwLockEndpointPtr, Tracked(endpoint_perm): Tracked<LockObjPerm<Endpoint, (), (), ENDPOINT_HAS_KILL_STATE>>,
    Tracked(lock_perm): Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<PagePerm4k>)
    requires
        endpoint_perm.is_init(),
        endpoint_perm.addr() == edp_ptr,
        endpoint_perm.value().is_init(),
        endpoint_perm.value().view().queue.len() == 0,
        endpoint_perm.value().locking_thread() == (RwLockState::Write { thrd_id: old(lctx).thread_id(), lock_id: lock_perm.token() }),
        lock_perm.state() is WriteLock,
        lock_perm.thread_id() == old(lctx).thread_id(),
        typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
        old(lctx).lock_phase() is Release,
    ensures
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).lock_phase() == old(lctx).lock_phase(),
        typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Endpoint(edp_ptr)),
        ret.view().is_init(),
        ret.view().addr() == edp_ptr,
{
    Tracked::assume_new()
}

impl KernelK {
    /// Remove a write-locked endpoint with an empty queue from `edp_mp` and reclaim its page memory.
    pub fn remove_endpoint_and_reclaim_4k_page_perm(
        &mut self, edp_ptr: RwLockEndpointPtr, Tracked(lock_perm): Tracked<LockPerm>, Tracked(lctx): Tracked<&mut LocalContext>,
    ) -> (ret: Tracked<PagePerm4k>)
        requires
            old(self).edp_mp.perms_wf(),
            old(self).edp_mp.dom().contains(edp_ptr),
            old(self).edp_mp.spec_index(edp_ptr).is_init(),
            old(self).edp_mp.spec_index(edp_ptr).view().queue.len() == 0,
            lock_perm.state() is WriteLock,
            lock_perm.thread_id() == old(lctx).thread_id(),
            lock_perm.token() == old(self).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            old(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Endpoint(edp_ptr)),
            *final(self) == (KernelK { edp_mp: final(self).edp_mp, ..*old(self) }),
            final(self).edp_mp.perms_wf(),
            final(self).edp_mp.dom() =~= old(self).edp_mp.dom().remove(edp_ptr),
            forall|e: RwLockEndpointPtr| #![trigger final(self).edp_mp.spec_index(e)]
                final(self).edp_mp.dom().contains(e) ==> final(self).edp_mp.spec_index(e) == old(self).edp_mp.spec_index(e),
            forall|e: RwLockEndpointPtr| #![trigger final(self).edp_mp.lock_id_by_key(e)]
                final(self).edp_mp.dom().contains(e) ==> final(self).edp_mp.lock_id_by_key(e) == old(self).edp_mp.lock_id_by_key(e),
            typed_lock_maps_aligned(final(self), final(lctx)),
            ret.view().is_init(),
            ret.view().addr() == edp_ptr,
    {
        proof { self.edp_mp.typed_lock_map_aligned_write_at(lctx.endpoint_lock_map(), lctx.thread_id(), edp_ptr); }
        let Tracked(endpoint_perm) = self.edp_mp.remove_with_perm(edp_ptr, Tracked(&*lctx));
        let ret = retype_endpoint_rwlock_to_4k_page_perm(edp_ptr, Tracked(endpoint_perm), Tracked(lock_perm), Tracked(&mut *lctx));
        proof { assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); }; }
        ret
    }
}
}
