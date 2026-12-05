use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_process_refund_quota_eof::*;

verus! {
/// Move only the killer's direct pending page refund to its process; thread quota and every allocator stay unchanged.
pub(crate) fn kill_refund_direct_quota(krnl: &mut KernelK, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, size: PageSize, counter: &mut usize,
    Tracked(lctx): Tracked<&mut LocalContext>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(krnl).prc_mp.dom().contains(prc_ptr),
        old(krnl).thrd_mp.dom().contains(thrd_ptr),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().owning_proc == prc_ptr,
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_clean(),
        !thread_is_dangling(old(krnl).thrd_mp.spec_index(thrd_ptr)),
        old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running,
        typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        process_perm.state() is WriteLock,
        process_perm.thread_id() == old(lctx).thread_id(),
        process_perm.lock_id() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
        thread_perm.state() is WriteLock,
        thread_perm.thread_id() == old(lctx).thread_id(),
        thread_perm.lock_id() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
        *old(counter) == match size {
            PageSize::SZ4k => old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k.view(),
            PageSize::SZ2m => old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_2m.view(),
            PageSize::SZ1g => old(krnl).thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_1g.view(),
        },
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        *final(lctx) == *old(lctx),
        *final(counter) == 0,
        kill_refund_direct_quota_eof_transition_framing(*old(krnl), *final(krnl), prc_ptr, thrd_ptr, size, *old(counter)),
{
    let amount = *counter;
    proof {
        process_perms_wf_at(krnl.prc_mp, prc_ptr); thread_perms_wf_at(krnl.thrd_mp, thrd_ptr);
        process_perms_wf_implies_map_perms_wf(krnl.prc_mp); thread_perms_wf_implies_map_perms_wf(krnl.thrd_mp);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
    }
    let (ctn_ptr, depth) = {
        let thread = krnl.thrd_mp.borrow_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(&*lctx), Tracked(thread_perm));
        (thread.owning_container, thread.container_depth)
    };
    proof {
        assert(match size {
            PageSize::SZ4k => krnl.prc_mp.spec_index(prc_ptr).view().quota_4k + amount <= usize::MAX,
            PageSize::SZ2m => krnl.prc_mp.spec_index(prc_ptr).view().quota_2m + amount <= usize::MAX,
            PageSize::SZ1g => krnl.prc_mp.spec_index(prc_ptr).view().quota_1g + amount <= usize::MAX,
        }) by {
            container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
            container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr);
            container_thread_wf_owned_thread_at(krnl.ctn_mp, krnl.thrd_mp, ctn_ptr, thrd_ptr);
            container_process_thread_quota_sums_bounded(&*krnl, ctn_ptr, prc_ptr, thrd_ptr);
        };
    }
    match size {
        PageSize::SZ4k => thread_map_clear_free_quota_pending_4k(&mut krnl.thrd_mp, thrd_ptr, depth, counter, Tracked(&*lctx), Tracked(thread_perm)),
        PageSize::SZ2m => thread_map_clear_free_quota_pending_2m(&mut krnl.thrd_mp, thrd_ptr, depth, counter, Tracked(&*lctx), Tracked(thread_perm)),
        PageSize::SZ1g => thread_map_clear_free_quota_pending_1g(&mut krnl.thrd_mp, thrd_ptr, depth, counter, Tracked(&*lctx), Tracked(thread_perm)),
    }
    {
        let process = krnl.prc_mp.borrow_mut_typed(prc_ptr, Ghost(lctx.process_lock_map()), Tracked(&*lctx), Tracked(process_perm));
        match size {
            PageSize::SZ4k => { process.quota_4k = process.quota_4k + amount; },
            PageSize::SZ2m => { process.quota_2m = process.quota_2m + amount; },
            PageSize::SZ1g => { process.quota_1g = process.quota_1g + amount; },
        }
    }
    proof {
        assert(kill_refund_direct_quota_eof_transition_framing(*old(krnl), *krnl, prc_ptr, thrd_ptr, size, amount)) by { reveal(kill_refund_direct_quota_eof_transition_framing); };
        kill_refund_direct_quota_eof(*old(krnl), *krnl, prc_ptr, thrd_ptr, size, amount);
        assert(typed_lock_maps_aligned(&*krnl, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
    }
}
}
