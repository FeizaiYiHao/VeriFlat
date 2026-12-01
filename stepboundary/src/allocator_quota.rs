use veriflat_kernel_core::*;
use vstd::prelude::*;

verus! {

/// A successful modeled quota acquisition leaves a distinct observer's already held quota cell intact.
pub fn acquire_quota_4k_preserves_observer_cell(
    map: &mut PageAllocatorUnLockedMap<ALLOCATOR_SIZE_4K>, target: RwLockPageAllocatorPtr, peer_key: RwLockPageAllocatorPtr,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(observer): Tracked<&LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        old(map).perms_wf(),
        old(map).dom().contains(target),
        old(map).spec_index(target).wf(),
        wlock_requires(old(map).spec_index(target).quota, old(lctx)),
        old(lctx).lock_id_acyclic(old(map).spec_index(target).quota.lock_id()),
        old(lctx).thread_id() != observer.thread_id(),
        old(map).typed_quota_lock_map_aligned(observer.allocator_quota_4k_lock_map(), observer.thread_id()),
        typed_lock_map_contains_mode(observer.allocator_quota_4k_lock_map(), peer_key, TypedLockMode::Write),
    ensures
        final(map).dom().contains(peer_key),
        final(map).spec_index(peer_key).quota == old(map).spec_index(peer_key).quota,
        final(map).spec_index(peer_key).quota.lock_id() == old(map).spec_index(peer_key).quota.lock_id(),
{
    let ret = map.wlock_quota(target, Tracked(lctx), Ghost(PageSize::SZ4k));
    assert(old(map).dom().contains(peer_key) && peer_key != target) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
    ret
}

}
