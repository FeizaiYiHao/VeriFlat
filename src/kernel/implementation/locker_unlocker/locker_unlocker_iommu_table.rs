// Module group: `locker_unlocker_iommu_table`, `locker_unlocker_iommu_root_table`, `locker_unlocker_iommu_eof`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;

// ---- locker_unlocker_iommu_table.rs ----
verus! {
impl KernelK {
    /// Write-locks one IOMMU table. The write lock is the IOTLB dirty marker: while it is held the table may hide leaves
    /// that attached domains still cache, and the holder releases it only with every leaf present.
    pub fn wlock_iommu_table(&mut self, iommu_table_ptr: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).it_mp.dom().contains(iommu_table_ptr),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_table_locks(),
            forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread)
                ==> old(self).thrd_mp.spec_index(held_thread).being_killed() || !(old(self).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
            forall|held_iommu_table: RwLockPageTableRoot| #![trigger old(lctx).iommu_table_lock_map().dom().contains(held_iommu_table)] old(lctx).iommu_table_lock_map().dom().contains(held_iommu_table) ==> held_iommu_table < iommu_table_ptr,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { it_mp: final(self).it_mp, ..*old(self) }),
            final(self).it_mp.unchanged_except(&old(self).it_mp, iommu_table_ptr),
            final(self).it_mp.lock_id_by_key(iommu_table_ptr) == old(self).it_mp.lock_id_by_key(iommu_table_ptr),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).it_mp.spec_index(iommu_table_ptr), final(self).it_mp.spec_index(iommu_table_ptr), old(self).it_mp.lock_id_by_key(iommu_table_ptr), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::IommuTable(iommu_table_ptr), TypedHeldLock { lock_id: final(self).it_mp.lock_id_by_key(iommu_table_ptr), mode: TypedLockMode::Write }),
    {
        proof {
            iommu_table_objects_wf_implies_map_perms_wf(old(self).it_mp);
            iommu_table_objects_wf_at(old(self).it_mp, iommu_table_ptr);
            assert(old(lctx).lock_id_acyclic(old(self).it_mp.lock_id_by_key(iommu_table_ptr))) by {
                reveal(LocalContext::lock_id_acyclic); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned);
                old(self).it_mp.perms_wf_implies_lock_id_by_key_at(iommu_table_ptr);
                reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
            };
            assert(!old(self).it_mp.spec_index(iommu_table_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).it_mp.spec_index(iommu_table_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).iommu_table_lock_map().dom().contains(iommu_table_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        let ret = self.it_mp.wlock(iommu_table_ptr, Tracked(&mut *lctx), Ghost(KernelObjId::IommuTable(iommu_table_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by {
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
            };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            wlock_iommu_table_eof(*old(self), *self, *old(lctx), iommu_table_ptr);
        }
        ret
    }

    pub fn wunlock_iommu_table(&mut self, iommu_table_ptr: RwLockPageTableRoot, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).it_mp.dom().contains(iommu_table_ptr),
            old(self).it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
            typed_lock_map_contains_mode(old(lctx).iommu_table_lock_map(), iommu_table_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { it_mp: final(self).it_mp, ..*old(self) }),
            final(self).it_mp.unchanged_except(&old(self).it_mp, iommu_table_ptr),
            final(self).it_mp.lock_id_by_key(iommu_table_ptr) == old(self).it_mp.lock_id_by_key(iommu_table_ptr),
            wunlock_ensures(old(self).it_mp.spec_index(iommu_table_ptr), final(self).it_mp.spec_index(iommu_table_ptr)),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::IommuTable(iommu_table_ptr), old(self).it_mp.lock_id_by_key(iommu_table_ptr)),
    {
        proof {
            assert(old(self).it_mp.perms_wf() && old(self).it_mp.spec_index(iommu_table_ptr).inv()) by { iommu_table_objects_wf_implies_map_perms_wf(old(self).it_mp); iommu_table_objects_wf_at(old(self).it_mp, iommu_table_ptr); };
            assert(old(lctx).lock_entry_contains(old(self).it_mp.lock_id_by_key(iommu_table_ptr), KernelObjId::IommuTable(iommu_table_ptr))) by {
                old(self).it_mp.typed_lock_map_aligned_write_at(old(lctx).iommu_table_lock_map(), old(lctx).thread_id(), iommu_table_ptr);
            };
        }
        assert(self.it_mp.spec_index(iommu_table_ptr).wlocked_by(&*lctx)) by { old(self).it_mp.typed_lock_map_aligned_write_at(old(lctx).iommu_table_lock_map(), old(lctx).thread_id(), iommu_table_ptr); };
        self.it_mp.wunlock(iommu_table_ptr, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::IommuTable(iommu_table_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by {
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_iommu_table_nonlock_fields_unchanged);
            };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            wunlock_iommu_table_eof(*old(self), *self, iommu_table_ptr);
        }
    }
}
} // verus!

// ---- locker_unlocker_iommu_root_table.rs ----
verus! {
impl KernelK {
    pub fn wlock_iommu_root_table(&mut self, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_table_locks(),
            forall|held_thread: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)] old(lctx).thread_lock_map().dom().contains(held_thread) ==> !(old(self).thrd_mp.spec_index(held_thread).view().state is SCHEDULED),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { irt: final(self).irt, ..*old(self) }),
            wlock_ensures(old(self).irt.lock(), final(self).irt.lock(), old(self).irt.lock_id(), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::IommuRootTable(old(self).irt.view().table_base()), TypedHeldLock { lock_id: old(self).irt.lock_id(), mode: TypedLockMode::Write }),
    {
        proof {
            assert(old(lctx).lock_id_acyclic(old(self).irt.lock_id())) by {
                reveal(LocalContext::lock_id_acyclic); reveal(UnLockedMap::typed_flag_lock_map_aligned);
                reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
            };
            assert(wlock_requires(old(self).irt.lock(), old(lctx))) by { reveal(iommu_root_table_typed_lock_map_aligned); };
        }
        let ret = self.irt.wlock(Tracked(&mut *lctx), Ghost(self.irt.lock_id()), Ghost(KernelObjId::IommuRootTable(self.irt.view().table_base())));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(iommu_root_table_typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            iommu_root_table_lock_op_eof(*old(self), *self);
        }
        ret
    }

    pub fn wunlock_iommu_root_table(&mut self, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).irt.locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).iommu_root_table_lock_map(), old(self).irt.view().table_base(), TypedLockMode::Write),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { irt: final(self).irt, ..*old(self) }),
            wunlock_ensures(old(self).irt.lock(), final(self).irt.lock()),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::IommuRootTable(old(self).irt.view().table_base()), old(self).irt.lock_id()),
    {
        proof { assert(old(self).irt.wlocked_by(old(lctx)) && old(lctx).lock_entry_contains(old(self).irt.lock_id(), KernelObjId::IommuRootTable(old(self).irt.view().table_base()))) by { reveal(iommu_root_table_typed_lock_map_aligned); }; }
        self.irt.wunlock(Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::IommuRootTable(self.irt.view().table_base())));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(iommu_root_table_typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            iommu_root_table_lock_op_eof(*old(self), *self);
        }
    }
}
}

// ---- locker_unlocker_iommu_eof.rs ----
verus! {
/// Closes `inv()` after `wlock_iommu_table`: only the table's lock state moved, and the IOTLB present-leaf clause does
/// not constrain a write-locked table.
pub(super) proof fn wlock_iommu_table_eof(pre: KernelK, post: KernelK, pre_lctx: LocalContext, iommu_table_ptr: RwLockPageTableRoot)
    requires
        pre.inv(),
        pre.it_mp.dom().contains(iommu_table_ptr),
        typed_lock_maps_aligned(&pre, &pre_lctx),
        post == (KernelK { it_mp: post.it_mp, ..pre }),
        post.it_mp.perms_wf(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        post.it_mp.spec_index(iommu_table_ptr).inv(),
        post.it_mp.spec_index(iommu_table_ptr).view() == pre.it_mp.spec_index(iommu_table_ptr).view(),
        post.it_mp.spec_index(iommu_table_ptr).view_rodata() == pre.it_mp.spec_index(iommu_table_ptr).view_rodata(),
        post.it_mp.spec_index(iommu_table_ptr).view_ghost() == pre.it_mp.spec_index(iommu_table_ptr).view_ghost(),
        post.it_mp.spec_index(iommu_table_ptr).being_killed() == pre.it_mp.spec_index(iommu_table_ptr).being_killed(),
        post.it_mp.spec_index(iommu_table_ptr).killer_info() == pre.it_mp.spec_index(iommu_table_ptr).killer_info(),
        !pre.it_mp.spec_index(iommu_table_ptr).locked(),
        post.it_mp.spec_index(iommu_table_ptr).locking_thread() is Write,
        post.it_mp.spec_index(iommu_table_ptr).locking_thread()->Write_thrd_id == pre_lctx.thread_id(),
    ensures
        post.inv(),
        post.it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
{
    assert(post.it_mp.spec_index(iommu_table_ptr).view().leaves_present()) by { reveal(iommu_table_objects_wf); reveal(iommu_table_hidden_leaves_only_when_wlocked); };
    assert(iommu_table_objects_wf(post.it_mp)) by { reveal(iommu_table_objects_wf); reveal(iommu_table_hidden_leaves_only_when_wlocked); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf); };
    assert(post.memory_management_inv()) by {
        process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post);
        iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); reveal(process_iommu_table_wf); reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf);
        assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
    };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
}

/// Closes `inv()` after `wunlock_iommu_table`: the released table's leaves are present, so its attached domains, which
/// cache a subset of them, cache only present leaves.
pub(super) proof fn wunlock_iommu_table_eof(pre: KernelK, post: KernelK, iommu_table_ptr: RwLockPageTableRoot)
    requires
        pre.inv(),
        pre.it_mp.dom().contains(iommu_table_ptr),
        pre.it_mp.spec_index(iommu_table_ptr).view().leaves_present(),
        post == (KernelK { it_mp: post.it_mp, ..pre }),
        post.it_mp.perms_wf(),
        post.it_mp.unchanged_except(&pre.it_mp, iommu_table_ptr),
        wunlock_ensures(pre.it_mp.spec_index(iommu_table_ptr), post.it_mp.spec_index(iommu_table_ptr)),
    ensures
        post.inv(),
{
    assert(iommu_table_objects_wf(post.it_mp)) by { reveal(iommu_table_objects_wf); reveal(iommu_table_hidden_leaves_only_when_wlocked); };
    assert(process_emptied_tables_wf(post.prc_mp, post.pt_mp, post.pt_lower.view(), post.it_mp, post.pg_arr)) by { reveal(process_emptied_tables_wf); reveal(process_iommu_table_wf); };
    assert(post.memory_management_inv()) by {
        process_kernel_pages_owner_wf_preserved_for_page_state_eq(pre, post);
        iommu_table_pages_wf_preserved_for_page_state_eq(pre.it_mp, post.it_mp, pre.pg_arr, post.pg_arr); reveal(process_iommu_table_wf); reveal(page_mappings_iommu_table_wf); reveal(container_process_page_iommu_table_wf);
        assert(pagetable_pci_mappings_wf(post.pci_bars.view(), post.pt_mp, post.pt_lower.view())) by { reveal(pagetable_pci_mappings_wf); };
    };
    assert(process_iommu_root_table_wf(post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_tlb_wf(post.iommu_tlb, post.irt.view(), post.prc_mp, post.it_mp)) by { reveal(iommu_tlb_wf); reveal(process_iommu_root_table_wf); reveal(process_iommu_table_wf); };
    assert(iommu_structure_cache_wf(post.iommu_tlb, post.irt.view(), post.it_mp)) by { reveal(iommu_structure_cache_wf); };
}

/// Closes `inv()` after an IOMMU root-table write lock or unlock: only the root table's lock state moved.
pub(super) proof fn iommu_root_table_lock_op_eof(pre: KernelK, post: KernelK)
    requires
        pre.inv(),
        post == (KernelK { irt: post.irt, ..pre }),
        post.irt.inv(),
        post.irt.view() == pre.irt.view(),
    ensures
        post.inv(),
{}
} // verus!
