//! Direct actor-owned writes in container creation and exclusive page-table locking.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub fn container_map_remove_owned_pages_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, ctn_ptr: RwLockContainerPtr, Ghost(pages): Ghost<Set<PagePtr>>,
    Tracked(lctx): Tracked<&LocalContext>, Tracked(container_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.dom().contains(ctn_ptr),
        old(krnl).ctn_mp.spec_index(ctn_ptr).inv(),
        old(krnl).ctn_mp.typed_lock_map_aligned(lctx.container_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        container_lock_perm.state() is WriteLock,
        container_lock_perm.thread_id() == lctx.thread_id(),
        container_lock_perm.lock_id() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
        old(krnl).ctn_mp.spec_index(ctn_ptr).wlocked_by_thread(lctx.thread_id()),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    container_map_remove_owned_pages(&mut krnl.ctn_mp, ctn_ptr, Ghost(pages), Tracked(lctx), Tracked(container_lock_perm));
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub fn thread_map_consume_new_container_staging_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, current_thrd_ptr: RwLockThreadPtr, thread_page: PagePtr, funding_page_count: usize,
    Ghost(consumed_4k_pages): Ghost<Set<PagePtr>>, Tracked(lctx): Tracked<&LocalContext>,
    Tracked(current_thread_lock_perm): Tracked<&LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        thread_perms_wf(old(krnl).thrd_mp),
        old(krnl).thrd_mp.dom().contains(current_thrd_ptr),
        old(krnl).thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), current_thrd_ptr, TypedLockMode::Write),
        current_thread_lock_perm.state() is WriteLock,
        current_thread_lock_perm.thread_id() == lctx.thread_id(),
        current_thread_lock_perm.lock_id() == old(krnl).thrd_mp.spec_index(current_thrd_ptr).locking_thread()->Write_lock_id,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_4k.view() == consumed_4k_pages.insert(thread_page),
        !consumed_4k_pages.contains(thread_page),
        consumed_4k_pages.len() == 8 + funding_page_count,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k >= 8,
        funding_page_count < old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_4k - 8,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().temp_alloc_cache_2m.view().len() == 2,
        old(krnl).thrd_mp.spec_index(current_thrd_ptr).view().quota_2m >= 2,
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    thread_map_consume_new_container_staging(&mut krnl.thrd_mp, current_thrd_ptr, thread_page, funding_page_count,
        Ghost(consumed_4k_pages), Tracked(lctx), Tracked(current_thread_lock_perm));
    assert(old(krnl).thrd_mp.spec_index(current_thrd_ptr).wlocked_by_thread(lctx.thread_id())) by {
        reveal(LockCell::wlocked_by);
        reveal(LockCell::wlocked_by_thread);
    };
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
        assert(process_objects_kept(section_start, *krnl, lctx.thread_id())) by {
            broadcast use Seq::lemma_index_contains;
        };
    };
}

pub fn pt_mp_wlock_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>,
) -> (ret: Tracked<LockPerm>)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(key),
        wlock_requires(old(krnl).pt_mp.spec_index(key), old(lctx)),
        old(lctx).lock_id_acyclic(LockId {
            container: old(krnl).pt_mp.spec_index(key).container_depth(),
            process: old(krnl).pt_mp.spec_index(key).process_depth(),
            major: old(krnl).pt_mp.spec_index(key).view().current_lock_major(),
            minor: seq![key],
        }),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    let ret = krnl.pt_mp.wlock(key, Tracked(&mut *lctx), Ghost(KernelObjId::PageTable(key)));
    let ghost pre = *old(krnl);
    let ghost post = *krnl;
    assert(forall|root: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), root)]
        pre.pt_mp.dom().contains(root)
            ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), root) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root)) by {
        broadcast use vstd::map::axiom_map_ext_equal;
    };
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        assert(table_roots_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
        };
    };
    ret
}

pub fn pt_mp_wunlock_carries_holdings(
    section_start: KernelK, krnl: &mut KernelK, key: RwLockPageTableRoot,
    Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), old(lctx).thread_id()),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().container_source() is Dynamic),
        !(old(krnl).pt_mp.spec_index(key).view_rodata().process_source() is Dynamic),
        old(krnl).pt_mp.perms_wf(),
        old(krnl).pt_mp.dom().contains(key),
        old(krnl).pt_mp.spec_index(key).wlocked_by(old(lctx)),
        old(krnl).pt_mp.spec_index(key).inv(),
        lock_perm.view().state() is WriteLock,
        lock_perm.view().thread_id() == old(lctx).thread_id(),
        lock_perm.view().lock_id() == old(krnl).pt_mp.spec_index(key).locking_thread()->Write_lock_id,
        old(lctx).lock_entry_contains(old(krnl).pt_mp.lock_id_by_key(key), KernelObjId::PageTable(key)),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), old(lctx).thread_id()),
{
    krnl.pt_mp.wunlock(key, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::PageTable(key)));
    let ghost pre = *old(krnl);
    let ghost post = *krnl;
    assert(forall|root: RwLockPageTableRoot| #![trigger whole_pagetable(post.pt_mp, post.pt_lower.view(), root)]
        pre.pt_mp.dom().contains(root)
            ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), root) == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), root)) by {
        broadcast use vstd::map::axiom_map_ext_equal;
    };
    assert(other_threads_holdings_kept(section_start, *krnl, old(lctx).thread_id())) by {
        reveal(other_threads_holdings_kept);
        assert(table_roots_kept(section_start, *krnl, old(lctx).thread_id())) by {
            reveal(other_threads_holdings_kept);
        };
    };
}

}
