//! Check shared-reader preservation at actual kernel lock calls.
use veriflat_kernel_core::*;
#[cfg(verus_keep_ghost)]
use veriflat_kernel_core::kernel::holder_lock_tokens;
use vstd::prelude::*;

verus! {
    pub fn rlock_cpu_set_preserves_observer_read(krnl: &mut KernelK, Ghost(observer): Ghost<LocalContext>, cpu_id: CpuId, cpu_set_ptr: RwLockCpuSetPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            cpu_id == old(lctx).cpu_id(),
            old(krnl).inv(),
            old(krnl).cpu_set_mp.dom().contains(cpu_set_ptr),
            !old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
            old(lctx).kernel_view_locking_state() is Acquire,
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
            forall|held_cpu_set: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(held_cpu_set)] old(lctx).cpu_set_lock_map().dom().contains(held_cpu_set)
                ==> held_cpu_set < cpu_set_ptr || old(krnl).cpu_set_mp.spec_index(held_cpu_set).being_killed(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            observer.thread_id() != old(lctx).thread_id(),
            typed_lock_maps_aligned(old(krnl), &observer),
            typed_lock_map_contains_mode(observer.cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Read),
        ensures
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            typed_lock_map_contains_mode(final(lctx).cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Read),
            holder_lock_tokens(final(krnl).cpu_set_mp.spec_index(cpu_set_ptr).locking_thread(), observer.thread_id())
                == holder_lock_tokens(old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).locking_thread(), observer.thread_id()),
            final(krnl).cpu_set_mp.spec_index(cpu_set_ptr).rlocked_by_thread(observer.thread_id()),
            final(krnl).cpu_set_mp.spec_index(cpu_set_ptr).view() == old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).view(),
    {
        let ret = krnl.rlock_cpu_set(cpu_id, cpu_set_ptr, Tracked(&mut *lctx));
        proof {
            assert(old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).rlocked_by_thread(observer.thread_id())) by {
                old(krnl).cpu_set_mp.typed_lock_map_aligned_read_at(observer.cpu_set_lock_map(), observer.thread_id(), cpu_set_ptr);
            };
        }
        ret
    }

    pub fn runlock_cpu_set_preserves_observer_read(krnl: &mut KernelK, Ghost(observer): Ghost<LocalContext>, cpu_id: CpuId, cpu_set_ptr: RwLockCpuSetPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            cpu_id == old(lctx).cpu_id(),
            old(krnl).inv(),
            old(krnl).cpu_set_mp.dom().contains(cpu_set_ptr),
            typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Read),
            lock_perm.view().state() is ReadLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).read_lock_perm_match(&lock_perm.view()),
            !old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).being_killed(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            observer.thread_id() != old(lctx).thread_id(),
            typed_lock_maps_aligned(old(krnl), &observer),
            typed_lock_map_contains_mode(observer.cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Read),
        ensures
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            !final(lctx).cpu_set_lock_map().dom().contains(cpu_set_ptr),
            holder_lock_tokens(final(krnl).cpu_set_mp.spec_index(cpu_set_ptr).locking_thread(), observer.thread_id())
                == holder_lock_tokens(old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).locking_thread(), observer.thread_id()),
            final(krnl).cpu_set_mp.spec_index(cpu_set_ptr).rlocked_by_thread(observer.thread_id()),
            final(krnl).cpu_set_mp.spec_index(cpu_set_ptr).view() == old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).view(),
    {
        krnl.runlock_cpu_set(cpu_id, cpu_set_ptr, Tracked(&mut *lctx), lock_perm);
        proof {
            assert(old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).rlocked_by_thread(observer.thread_id())) by {
                old(krnl).cpu_set_mp.typed_lock_map_aligned_read_at(observer.cpu_set_lock_map(), observer.thread_id(), cpu_set_ptr);
            };
        }
    }

    pub fn rlock_pagetable_preserves_observer_read(krnl: &mut KernelK, Ghost(observer): Ghost<LocalContext>, cpu_id: CpuId, pagetable_ptr: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            cpu_id == old(lctx).cpu_id(),
            old(krnl).inv(),
            old(krnl).pt_mp.dom().contains(pagetable_ptr),
            old(lctx).kernel_view_locking_state() is Acquire,
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_table_locks(),
            forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
                ==> old(krnl).thrd_mp.spec_index(held_thread).being_killed() || !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
            forall|held_pagetable: RwLockPageTableRoot| #![trigger old(lctx).pagetable_lock_map().dom().contains(held_pagetable)] old(lctx).pagetable_lock_map().dom().contains(held_pagetable) ==> held_pagetable < pagetable_ptr,
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            observer.thread_id() != old(lctx).thread_id(),
            typed_lock_maps_aligned(old(krnl), &observer),
            typed_lock_map_contains_mode(observer.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        ensures
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            typed_lock_map_contains_mode(final(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
            holder_lock_tokens(final(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread(), observer.thread_id())
                == holder_lock_tokens(old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread(), observer.thread_id()),
            final(krnl).pt_mp.spec_index(pagetable_ptr).rlocked_by_thread(observer.thread_id()),
            final(krnl).pt_mp.spec_index(pagetable_ptr).view() == old(krnl).pt_mp.spec_index(pagetable_ptr).view(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_4k()
                == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_2m()
                == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_1g()
                == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_1g(),
    {
        let ret = krnl.rlock_pagetable(cpu_id, pagetable_ptr, Tracked(&mut *lctx));
        proof {
            assert(old(krnl).pt_mp.spec_index(pagetable_ptr).rlocked_by_thread(observer.thread_id())) by {
                old(krnl).pt_mp.typed_lock_map_aligned_read_at(observer.pagetable_lock_map(), observer.thread_id(), pagetable_ptr);
            };
        }
        ret
    }

    pub fn runlock_pagetable_preserves_observer_read(krnl: &mut KernelK, Ghost(observer): Ghost<LocalContext>, cpu_id: CpuId, pagetable_ptr: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            cpu_id == old(lctx).cpu_id(),
            old(krnl).inv(),
            old(krnl).pt_mp.dom().contains(pagetable_ptr),
            typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
            forall|w: WindowVa| #![trigger old(lctx).pagetable_window_lock_map().dom().contains((pagetable_ptr, w))] !old(lctx).pagetable_window_lock_map().dom().contains((pagetable_ptr, w)),
            lock_perm.view().state() is ReadLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            old(krnl).pt_mp.spec_index(pagetable_ptr).read_lock_perm_match(&lock_perm.view()),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            observer.thread_id() != old(lctx).thread_id(),
            typed_lock_maps_aligned(old(krnl), &observer),
            typed_lock_map_contains_mode(observer.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        ensures
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            !final(lctx).pagetable_lock_map().dom().contains(pagetable_ptr),
            holder_lock_tokens(final(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread(), observer.thread_id())
                == holder_lock_tokens(old(krnl).pt_mp.spec_index(pagetable_ptr).locking_thread(), observer.thread_id()),
            final(krnl).pt_mp.spec_index(pagetable_ptr).rlocked_by_thread(observer.thread_id()),
            final(krnl).pt_mp.spec_index(pagetable_ptr).view() == old(krnl).pt_mp.spec_index(pagetable_ptr).view(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_4k()
                == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_4k(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_2m()
                == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_2m(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), pagetable_ptr).mapping_1g()
                == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), pagetable_ptr).mapping_1g(),
    {
        krnl.runlock_pagetable(cpu_id, pagetable_ptr, Tracked(&mut *lctx), lock_perm);
        proof {
            assert(old(krnl).pt_mp.spec_index(pagetable_ptr).rlocked_by_thread(observer.thread_id())) by {
                old(krnl).pt_mp.typed_lock_map_aligned_read_at(observer.pagetable_lock_map(), observer.thread_id(), pagetable_ptr);
            };
        }
    }

    pub fn lock_pagetable_window_preserves_sibling_window(krnl: &mut KernelK, Ghost(observer): Ghost<LocalContext>, Ghost(sibling): Ghost<WindowVa>, root: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, Tracked(big): Tracked<&LockPerm>,
        Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            big.state() is ReadLock,
            old(krnl).inv(),
            old(krnl).pt_mp.dom().contains(root),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).kernel_l4_end() <= l4i && pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            va_2m_valid(spec_index2va((l4i, l3i, l2i, 0))),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_exists(l4i, l3i),
            old(lctx).kernel_view_locking_state() is Acquire,
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(krnl).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page)
                ==> old(krnl).pg_arr.spec_index(held_page).view().view().orders_below_table_locks(),
            forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
                ==> old(krnl).thrd_mp.spec_index(held_thread).being_killed() || !(old(krnl).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
            typed_lock_map_2d_ids_lt(old(lctx).pagetable_window_lock_map(), window_lock_id(root, l4i, l3i, l2i)),
            old(lctx).pagetable_lock_map().dom().contains(root),
            big.thread_id() == old(lctx).thread_id(),
            big.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Write),
            big.state() is WriteLock ==> big.lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
            big.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
            big.state() is ReadLock ==> old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), big.lock_id()),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            observer.thread_id() != old(lctx).thread_id(),
            typed_lock_maps_aligned(old(krnl), &observer),
            typed_lock_map_contains_mode(observer.pagetable_window_lock_map(), (root, sibling), TypedLockMode::Write),
            va_2m_valid(sibling.va),
            sibling.va != spec_index2va((l4i, l3i, l2i, 0)),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).kernel_l4_end() <= spec_v2l4index(sibling.va),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_exists(spec_v2l4index(sibling.va), spec_v2l3index(sibling.va)),
        ensures
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            typed_lock_map_contains_mode(final(lctx).pagetable_window_lock_map(), (root, WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) }), TypedLockMode::Write),
            final(krnl).pt_mp.spec_index(root).locking_thread() == old(krnl).pt_mp.spec_index(root).locking_thread(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_view(sibling) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_view(sibling),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_4k() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).mapping_4k(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_2m() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).mapping_2m(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_1g() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).mapping_1g(),
    {
        krnl.lock_pagetable_window::<false>(root, l4i, l3i, l2i, Tracked(big), Tracked(&mut *lctx))
    }

    pub fn unlock_pagetable_window_preserves_sibling_window(krnl: &mut KernelK, Ghost(observer): Ghost<LocalContext>, Ghost(sibling): Ghost<WindowVa>, root: RwLockPageTableRoot, l4i: L4Index, l3i: L3Index, l2i: L2Index, Tracked(big): Tracked<&LockPerm>,
        Tracked(lctx): Tracked<&mut LocalContext>, lp: Tracked<LockPerm>)
        requires
            big.state() is ReadLock,
            old(krnl).inv(),
            old(krnl).pt_mp.dom().contains(root),
            pei_valid(l4i),
            pei_valid(l3i),
            pei_valid(l2i),
            typed_lock_map_contains_mode(old(lctx).pagetable_window_lock_map(), (root, WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) }), TypedLockMode::Write),
            lp.view().state() is WriteLock,
            lp.view().thread_id() == old(lctx).thread_id(),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.l2_owner(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_l2_page(l4i, l3i), l2i)
                == (RwLockState::Write { thread_id: lp.view().thread_id(), lock_id: lp.view().lock_id() }),
            big.thread_id() == old(lctx).thread_id(),
            big.state() is WriteLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Write),
            big.state() is WriteLock ==> big.lock_id() == old(krnl).pt_mp.spec_index(root).locking_thread()->Write_lock_id,
            big.state() is ReadLock ==> typed_lock_map_contains_mode(old(lctx).pagetable_lock_map(), root, TypedLockMode::Read),
            big.state() is ReadLock ==> old(krnl).pt_mp.spec_index(root).locking_thread()->Read_reader_map.contains_pair(old(lctx).thread_id(), big.lock_id()),
            !(big.state() is WriteLock) ==> whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_leaves_present(WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) }),
            !(big.state() is WriteLock)
                ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.window_stale_cpus.dom().contains((whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_l2_page(l4i, l3i), l2i)),
            !(big.state() is WriteLock) ==> !whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).lower.l2_entry_hides_l1(whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_l2_page(l4i, l3i), l2i),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            observer.thread_id() != old(lctx).thread_id(),
            typed_lock_maps_aligned(old(krnl), &observer),
            typed_lock_map_contains_mode(observer.pagetable_window_lock_map(), (root, sibling), TypedLockMode::Write),
            va_2m_valid(sibling.va),
            sibling.va != spec_index2va((l4i, l3i, l2i, 0)),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).kernel_l4_end() <= spec_v2l4index(sibling.va),
            whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_exists(spec_v2l4index(sibling.va), spec_v2l3index(sibling.va)),
        ensures
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            !final(lctx).pagetable_window_lock_map().dom().contains((root, WindowVa { va: spec_index2va((l4i, l3i, l2i, 0)) })),
            final(krnl).pt_mp.spec_index(root).locking_thread() == old(krnl).pt_mp.spec_index(root).locking_thread(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).window_view(sibling) == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).window_view(sibling),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_4k() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).mapping_4k(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_2m() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).mapping_2m(),
            whole_pagetable(final(krnl).pt_mp, final(krnl).pt_lower.view(), root).mapping_1g() == whole_pagetable(old(krnl).pt_mp, old(krnl).pt_lower.view(), root).mapping_1g(),
    {
        krnl.unlock_pagetable_window::<false>(root, l4i, l3i, l2i, Tracked(big), Tracked(&mut *lctx), lp);
    }
}
