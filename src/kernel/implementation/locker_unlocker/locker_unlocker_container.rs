// Module group: `locker_unlocker_container`, `locker_unlocker_container_eof`, `locker_unlocker_quota_4k`, `locker_unlocker_quota_2m`. Neighbours in declaration order, merged so that Verus verifies them in one bucket.
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use super::locker_unlocker_allocator_eof::{allocator_acquire_conditions_implies_lock_id_acyclic, allocator_4k_lock_op_eof, allocator_2m_lock_op_eof};

// ---- locker_unlocker_container.rs ----
verus! {
impl KernelK {
    /// Dynamically write-lock the running context's container for the concrete process owner `write_owner`, which ends the
    /// caller's Acquire phase: the existing kill record, or a shallower live dynamic holder, is reported without any change.
    pub fn wlock_container_unless_killed(&mut self, ctn_ptr: RwLockContainerPtr, write_owner: LockOwnerId,
        Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: DynamicWLockResult)
        requires
            old(self).inv(),
            old(self).ctn_mp.dom().contains(ctn_ptr),
            old(lctx).lock_phase() is Acquire,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom().is_empty(),
            old(lctx).endpoint_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pagetable_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
            old(lctx).allocator_cache_1g_lock_map().dom().is_empty(),
            old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            !old(lctx).cpu_lock_map().dom().is_empty(),
            (forall|held_cpu_id: CpuId|
                #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)]
                old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> {
                    &&& index_valid(NUM_CPUS, held_cpu_id)
                    &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().owning_ctn == ctn_ptr
                    &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                    &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().ctn_depth == old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth
                    &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().current_prc is Some
                    &&& write_owner == LockOwnerId::Some(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().prc_depth)
                }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            // ---- Kernel-wide invariant re-established ----
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            // ---- Every held lock and its dynamic lock id still match lctx (success: container locked; failure: no-op) ----
            typed_lock_maps_aligned(final(self), final(lctx)),
            // ---- Field framing: only ctn_mp's lock state moves ----
            *final(self) == (KernelK { ctn_mp: final(self).ctn_mp, ..*old(self) }),
            // ---- ctn_mp: only the targeted entry's lock state (success) or nothing at all (failure) changed ----
            final(self).ctn_mp.unchanged_except(&old(self).ctn_mp, ctn_ptr),
            final(self).ctn_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            // ---- Killed or depth conflict: complete no-op ----
            !(ret is Acquired) ==> {
                &&& final(self).ctn_mp.spec_index(ctn_ptr) == old(self).ctn_mp.spec_index(ctn_ptr)
                &&& *final(lctx) == *old(lctx)
            },
            ret is Killed ==> old(self).ctn_mp.spec_index(ctn_ptr).killer_info() == Some(ret->Killed_0.view()),
            ret is DepthConflict ==> {
                &&& !old(self).ctn_mp.spec_index(ctn_ptr).being_killed()
                &&& old(self).ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(ret->DepthConflict_observed_owner)
                &&& ret->DepthConflict_observed_owner < write_owner
            },
            // ---- Success: container locked by us under the requested candidate id ----
            ret is Acquired ==> {
                let new_c = final(self).ctn_mp.spec_index(ctn_ptr);
                let lock_id = dynamic_container_lock_id(ctn_ptr, old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth, write_owner);
                &&& !old(self).ctn_mp.spec_index(ctn_ptr).being_killed()
                &&& !old(self).ctn_mp.spec_index(ctn_ptr).locked()
                &&& !old(self).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty()
                &&& new_c.locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: ret->Acquired_0.view().token() }
                &&& new_c.inv()
                &&& new_c.view() == old(self).ctn_mp.spec_index(ctn_ptr).view()
                &&& new_c.view_rodata() == old(self).ctn_mp.spec_index(ctn_ptr).view_rodata()
                &&& new_c.view_ghost() == old(self).ctn_mp.spec_index(ctn_ptr).view_ghost()
                &&& new_c.control() == LockControl::WriteOwner(write_owner)
                &&& ret->Acquired_0.view().state() is WriteLock
                &&& ret->Acquired_0.view().lock_id() == lock_id
                &&& ret->Acquired_0.view().thread_id() == final(lctx).thread_id()
                &&& final(self).ctn_mp.lock_id_by_key(ctn_ptr) == lock_id
                &&& final(lctx).lock_phase() is Release
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Container(ctn_ptr), TypedHeldLock { lock_id, mode: TypedLockMode::Write })
            },
    {
        proof {
            container_objects_wf_implies_map_perms_wf(old(self).ctn_mp);
            container_objects_wf_at(old(self).ctn_mp, ctn_ptr);
            if !old(self).ctn_mp.spec_index(ctn_ptr).being_killed() {
                let lock_id = dynamic_container_lock_id(ctn_ptr, old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth, write_owner);
                assert(old(lctx).lock_id_acyclic(lock_id)) by { reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); };
            }
            assert(!old(self).ctn_mp.spec_index(ctn_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).ctn_mp.spec_index(ctn_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).container_lock_map().dom().contains(ctn_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        let lock_id = Ghost(dynamic_container_lock_id(ctn_ptr, self.ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth, write_owner));
        let res = self.ctn_mp.dynamic_wlock(ctn_ptr, Tracked(&mut *lctx), lock_id, Ghost(KernelObjId::Container(ctn_ptr)), write_owner);
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            wlock_container_eof(*old(self), *self, ctn_ptr, write_owner, res is Acquired);
        }
        res
    }

    /// Write-lock a child of a container the killer write-holds and mark it for the killer running on this cpu. A
    /// container another killer already marked is left untouched. On success the held entry moves to the sunk id a
    /// marked object reports. The acquisition requests the killer owner `Min`, so it never reports a depth conflict.
    pub fn try_wlock_container_and_mark_kill(&mut self, ctn_ptr: RwLockContainerPtr, Ghost(killer_info): Ghost<KillerInfo>, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).ctn_mp.dom().contains(ctn_ptr),
            !old(lctx).container_lock_map().dom().contains(ctn_ptr),
            old(lctx).lock_phase() is Acquire,
            ({
                let cpu = old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
                let container = old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view();
                &&& killer_held_context(*old(self), *old(lctx), cpu.current_prc->Some_0, cpu.current_thrd->Some_0, old(lctx).container_lock_map().dom())
                &&& killer_info.prc_ptr == cpu.current_prc->Some_0
                &&& container.parent is Some
                &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), container.parent->Some_0, TypedLockMode::Write)
                &&& container.depth > cpu.ctn_depth
            }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(self).inv(),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { ctn_mp: final(self).ctn_mp, ..*old(self) }),
            final(self).ctn_mp.unchanged_except(&old(self).ctn_mp, ctn_ptr),
            final(self).ctn_mp.perms_wf(),
            final(self).ctn_mp.spec_index(ctn_ptr).view() == old(self).ctn_mp.spec_index(ctn_ptr).view(),
            final(self).ctn_mp.spec_index(ctn_ptr).view_rodata() == old(self).ctn_mp.spec_index(ctn_ptr).view_rodata(),
            final(self).ctn_mp.spec_index(ctn_ptr).view_ghost() == old(self).ctn_mp.spec_index(ctn_ptr).view_ghost(),
            (ret is None) == old(self).ctn_mp.spec_index(ctn_ptr).being_killed(),
            ret is None ==> {
                &&& final(self).ctn_mp.spec_index(ctn_ptr) == old(self).ctn_mp.spec_index(ctn_ptr)
                &&& *final(lctx) == *old(lctx)
            },
            ret is Some ==> {
                &&& !old(self).ctn_mp.spec_index(ctn_ptr).locked()
                &&& !old(self).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty()
                &&& final(self).ctn_mp.spec_index(ctn_ptr).being_killed()
                &&& final(self).ctn_mp.spec_index(ctn_ptr).killer_info() == Some(killer_info)
                &&& final(self).ctn_mp.spec_index(ctn_ptr).locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: ret.unwrap().view().token() }
                &&& ret.unwrap().view().state() is WriteLock
                &&& ret.unwrap().view().thread_id() == final(lctx).thread_id()
                &&& final(lctx).lock_phase() is Release
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Container(ctn_ptr), TypedHeldLock { lock_id: final(self).ctn_mp.lock_id_by_key(ctn_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            container_objects_wf_implies_map_perms_wf(old(self).ctn_mp);
            container_objects_wf_at(old(self).ctn_mp, ctn_ptr);
            if !old(self).ctn_mp.spec_index(ctn_ptr).being_killed() {
                assert(old(lctx).lock_id_acyclic(dynamic_container_lock_id(ctn_ptr, old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth, LockOwnerId::Min))) by {
                    let cpu_id = old(lctx).cpu_id();
                    let cpu = old(self).cpu_arr.spec_index(cpu_id).view().view().view();
                    thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, cpu_id); process_cpu_wf_at(old(self).prc_mp, old(self).cpu_arr, cpu_id);
                    container_cpu_wf_cpu_at(old(self).ctn_mp, old(self).cpu_set_mp, old(self).cpu_arr, cpu_id);
                    process_thread_wf_thread_at(old(self).prc_mp, old(self).thrd_mp, cpu.current_thrd->Some_0);
                    process_thread_wf_ctn_depth_at(old(self).ctn_mp, old(self).prc_mp, old(self).thrd_mp, old(self).thrd_mp.spec_index(cpu.current_thrd->Some_0).view().owning_prc, cpu.current_thrd->Some_0);
                    container_process_wf_process_at(old(self).ctn_mp, old(self).prc_mp, cpu.current_prc->Some_0);
                    reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                };
            }
            assert(!old(self).ctn_mp.spec_index(ctn_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).ctn_mp.spec_index(ctn_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).container_lock_map().dom().contains(ctn_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        let lock_id = Ghost(dynamic_container_lock_id(ctn_ptr, self.ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth, LockOwnerId::Min));
        let res = self.ctn_mp.try_wlock_dynamic_and_mark_kill(ctn_ptr, Tracked(&mut *lctx), lock_id, Ghost(KernelObjId::Container(ctn_ptr)), Ghost(LockOwnerId::Min), Ghost(killer_info));
        proof {
            if res is Some {
                let entry = TypedHeldLock { lock_id: lock_id.view(), mode: TypedLockMode::Write };
                lctx.update_lock_id(KernelObjId::Container(ctn_ptr), lock_id.view(), self.ctn_mp.lock_id_by_key(ctn_ptr));
                map_insert_twice_implies_eq_last_insert(old(lctx).container_lock_map(), ctn_ptr, entry, TypedHeldLock { lock_id: self.ctn_mp.lock_id_by_key(ctn_ptr), mode: TypedLockMode::Write });
            }
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            mark_kill_container_eof(*old(self), *self, *old(lctx), ctn_ptr, killer_info, res is Some);
        }
        res
    }

    /// Release this thread's live dynamic write acquisition of a live container through `LockedMap::dynamic_wunlock`, as the
    /// first release of the caller's section, and re-establish `inv()`. The entry becomes unlocked with a clear control word and unchanged payload, rodata, and
    /// ghost state (`dynamic_wunlock_ensures`); every other entry and `KernelK` field is unchanged, and the typed
    /// held-lock maps lose the container entry (`unlock_ensures`).
    pub fn wunlock_container(&mut self, ctn_ptr: RwLockContainerPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).ctn_mp.dom().contains(ctn_ptr),
            old(self).ctn_mp.spec_index(ctn_ptr).being_killed() == false,
            old(lctx).lock_phase() is Acquire,
            forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && old(self).ctn_mp.spec_index(c).killer_info() is Some
                ==> old(self).ctn_mp.spec_index(c).view_rodata().view().parent != Some(ctn_ptr),
            !old(self).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
            forall|t: RwLockThreadPtr, i: PageIndex| #![trigger old(lctx).thread_lock_map().dom().contains(t), old(self).pg_arr.spec_index(i).view().view().state]
                old(lctx).thread_lock_map().dom().contains(t) && !old(self).thrd_mp.spec_index(t).view().temp_alloc_empty() && index_valid(NUM_PAGES, i)
                && old(self).pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr && {
                    let state = old(self).pg_arr.spec_index(i).view().view().state;
                    state == (PageState::Owned4k { thrd_ptr: t }) || state == (PageState::Owned2m { thrd_ptr: t }) || state == (PageState::Owned1g { thrd_ptr: t })
                } ==> old(self).thrd_mp.spec_index(t).view().owning_ctn == ctn_ptr,
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            // ---- Kernel-wide invariant re-established ----
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            // ---- Every held lock and its dynamic lock id still match lctx (container now released) ----
            typed_lock_maps_aligned(final(self), final(lctx)),
            // ---- Field framing: only ctn_mp's lock state moves ----
            *final(self) == (KernelK { ctn_mp: final(self).ctn_mp, ..*old(self) }),
            // ---- ctn_mp: only the targeted entry's lock state changed (now unlocked) ----
            final(self).ctn_mp.unchanged_except(&old(self).ctn_mp, ctn_ptr),
            dynamic_wunlock_ensures(old(self).ctn_mp.spec_index(ctn_ptr), final(self).ctn_mp.spec_index(ctn_ptr)),
            unlock_ensures(old(lctx), final(lctx), KernelObjId::Container(ctn_ptr), old(self).ctn_mp.lock_id_by_key(ctn_ptr)),
    {
        proof {
            assert(old(self).ctn_mp.perms_wf() && old(self).ctn_mp.spec_index(ctn_ptr).inv()) by { container_objects_wf_implies_map_perms_wf(old(self).ctn_mp); container_objects_wf_at(old(self).ctn_mp, ctn_ptr); };
            assert(old(lctx).lock_entry_contains(old(self).ctn_mp.lock_id_by_key(ctn_ptr), KernelObjId::Container(ctn_ptr))) by {
                old(self).ctn_mp.typed_lock_map_aligned_write_at(old(lctx).container_lock_map(), old(lctx).thread_id(), ctn_ptr);
            };
        }
        assert(self.ctn_mp.spec_index(ctn_ptr).wlocked_by(&*lctx)) by { old(self).ctn_mp.typed_lock_map_aligned_write_at(old(lctx).container_lock_map(), old(lctx).thread_id(), ctn_ptr); };
        self.ctn_mp.dynamic_wunlock(ctn_ptr, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::Container(ctn_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            assert(self.inv()) by { reveal(LockedMap::typed_lock_map_aligned); wunlock_container_eof(*old(self), *self, *old(lctx), ctn_ptr); };
        }
    }
}
} // verus!

// ---- locker_unlocker_container_eof.rs ----
verus! {
/// Closes `inv()` after `wlock_container_unless_killed`: only the target entry's lock state moved.
pub(super) proof fn wlock_container_eof(pre: KernelK, post: KernelK, ctn_ptr: RwLockContainerPtr, requested: LockOwnerId, acquired: bool)
    requires
        pre.inv(),
        post == (KernelK { ctn_mp: post.ctn_mp, ..pre }),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        !acquired ==> post.ctn_mp.spec_index(ctn_ptr) == pre.ctn_mp.spec_index(ctn_ptr),
        acquired ==> requested != LockOwnerId::Min,
        acquired ==> {
            &&& !pre.ctn_mp.spec_index(ctn_ptr).being_killed()
            &&& !pre.ctn_mp.spec_index(ctn_ptr).locked()
            &&& post.ctn_mp.spec_index(ctn_ptr).inv()
            &&& post.ctn_mp.spec_index(ctn_ptr).view() == pre.ctn_mp.spec_index(ctn_ptr).view()
            &&& post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata()
            &&& post.ctn_mp.spec_index(ctn_ptr).view_ghost() == pre.ctn_mp.spec_index(ctn_ptr).view_ghost()
            &&& post.ctn_mp.spec_index(ctn_ptr).control() == LockControl::WriteOwner(requested)
        },
    ensures
        post.inv(),
        acquired ==> !pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
{
    assert(acquired ==> !pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty()) by { reveal(container_objects_wf); };
    assert(container_objects_wf(post.ctn_mp)) by { reveal(container_objects_wf); reveal(container_tree_fields_wf); };
    assert(container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp)) by { container_lock_op_implies_container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp, ctn_ptr); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_container_invariant_fields(pre, post); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(cpu_own_container_write_owner_wf(post.ctn_mp, post.cpu_arr)) by {
        cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    };
    assert(post.process_management_inv()) by { process_management_inv_preserved_for_container_invariant_fields(pre, post); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_container_invariant_fields(pre, post); };
}

/// Closes `inv()` after `try_wlock_container_and_mark_kill`: the target is write-locked by the killer's thread and
/// marked for the killer, whose parent container that thread write-holds.
pub(super) proof fn mark_kill_container_eof(pre: KernelK, post: KernelK, pre_lctx: LocalContext, ctn_ptr: RwLockContainerPtr, killer_info: KillerInfo, marked: bool)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        ({
            let cpu = pre.cpu_arr.spec_index(pre_lctx.cpu_id()).view().view().view();
            let container = pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view();
            &&& killer_held_context(pre, pre_lctx, cpu.current_prc->Some_0, cpu.current_thrd->Some_0, pre_lctx.container_lock_map().dom())
            &&& killer_info.prc_ptr == cpu.current_prc->Some_0
            &&& container.parent is Some
            &&& typed_lock_map_contains_mode(pre_lctx.container_lock_map(), container.parent->Some_0, TypedLockMode::Write)
            &&& container.depth > cpu.ctn_depth
        }),
        typed_lock_maps_aligned(&pre, &pre_lctx),
        post == (KernelK { ctn_mp: post.ctn_mp, ..pre }),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        post.ctn_mp.spec_index(ctn_ptr).view() == pre.ctn_mp.spec_index(ctn_ptr).view(),
        post.ctn_mp.spec_index(ctn_ptr).view_rodata() == pre.ctn_mp.spec_index(ctn_ptr).view_rodata(),
        post.ctn_mp.spec_index(ctn_ptr).view_ghost() == pre.ctn_mp.spec_index(ctn_ptr).view_ghost(),
        !marked ==> post.ctn_mp.spec_index(ctn_ptr) == pre.ctn_mp.spec_index(ctn_ptr),
        marked ==> {
            &&& !pre.ctn_mp.spec_index(ctn_ptr).being_killed()
            &&& !pre.ctn_mp.spec_index(ctn_ptr).locked()
            &&& post.ctn_mp.spec_index(ctn_ptr).being_killed()
            &&& post.ctn_mp.spec_index(ctn_ptr).killer_info() == Some(killer_info)
            &&& post.ctn_mp.spec_index(ctn_ptr).inv()
            &&& post.ctn_mp.spec_index(ctn_ptr).locking_thread() is Write
            &&& post.ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_thrd_id == pre_lctx.thread_id()
        },
    ensures
        post.inv(),
        marked ==> !pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
{
    assert(marked ==> !pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty()) by { reveal(container_objects_wf); };
    assert(container_objects_wf(post.ctn_mp)) by { reveal(container_objects_wf); reveal(container_tree_fields_wf); };
    assert(container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp)) by { container_lock_op_implies_container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp, ctn_ptr); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by { reveal(page_object_owner_wf); reveal(container_owned_pages_wf); };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_container_invariant_fields(pre, post); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by {
        let cpu = pre.cpu_arr.spec_index(pre_lctx.cpu_id()).view().view().view();
        reveal(container_kill_mark_wf);
        pre.prc_mp.typed_lock_map_aligned_write_at(pre_lctx.process_lock_map(), pre_lctx.thread_id(), cpu.current_prc->Some_0);
        pre.ctn_mp.typed_lock_map_aligned_write_at(pre_lctx.container_lock_map(), pre_lctx.thread_id(), pre.ctn_mp.spec_index(ctn_ptr).view_rodata().view().parent->Some_0);
    };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(cpu_own_container_write_owner_wf(post.ctn_mp, post.cpu_arr)) by { reveal(cpu_own_container_write_owner_wf); reveal(container_cpu_wf); };
    assert(post.process_management_inv()) by { process_management_inv_preserved_for_container_invariant_fields(pre, post); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_container_invariant_fields(pre, post); };
}

/// Closes `inv()` after `wunlock_container`: the released container still owns a process, is not marked, and is the
/// parent of no marked container this thread holds.
pub(super) proof fn wunlock_container_eof(pre: KernelK, post: KernelK, pre_lctx: LocalContext, ctn_ptr: RwLockContainerPtr)
    requires
        pre.inv(),
        pre.ctn_mp.dom().contains(ctn_ptr),
        pre.ctn_mp.spec_index(ctn_ptr).being_killed() == false,
        forall|c: RwLockContainerPtr| #![trigger pre_lctx.container_lock_map().dom().contains(c)] pre_lctx.container_lock_map().dom().contains(c) && pre.ctn_mp.spec_index(c).killer_info() is Some
            ==> pre.ctn_mp.spec_index(c).view_rodata().view().parent != Some(ctn_ptr),
        typed_lock_map_contains_mode(pre_lctx.container_lock_map(), ctn_ptr, TypedLockMode::Write),
        typed_lock_maps_aligned(&pre, &pre_lctx),
        !pre.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        forall|t: RwLockThreadPtr, i: PageIndex| #![trigger pre.thrd_mp.spec_index(t), pre.pg_arr.spec_index(i).view().view().state]
            pre.thrd_mp.dom().contains(t) && pre.thrd_mp.spec_index(t).wlocked_by_thread(pre_lctx.thread_id()) && !pre.thrd_mp.spec_index(t).view().temp_alloc_empty() && index_valid(NUM_PAGES, i)
                && pre.pg_arr.spec_index(i).view().view().owning_ctn == ctn_ptr && {
                let state = pre.pg_arr.spec_index(i).view().view().state;
                state == (PageState::Owned4k { thrd_ptr: t }) || state == (PageState::Owned2m { thrd_ptr: t }) || state == (PageState::Owned1g { thrd_ptr: t })
            } ==> pre.thrd_mp.spec_index(t).view().owning_ctn == ctn_ptr,
        post == (KernelK { ctn_mp: post.ctn_mp, ..pre }),
        post.ctn_mp.perms_wf(),
        post.ctn_mp.unchanged_except(&pre.ctn_mp, ctn_ptr),
        dynamic_wunlock_ensures(pre.ctn_mp.spec_index(ctn_ptr), post.ctn_mp.spec_index(ctn_ptr)),
    ensures
        post.inv(),
{
    assert(container_objects_wf(post.ctn_mp)) by { reveal(container_objects_wf); reveal(container_tree_fields_wf); };
    assert(container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp)) by { container_lock_op_implies_container_invariant_fields_unchanged(pre.ctn_mp, post.ctn_mp, ctn_ptr); };
    assert(page_object_owner_wf(post.ctn_mp, post.thrd_mp, post.pg_arr)) by {
        reveal(page_object_owner_wf); reveal(container_owned_pages_wf);
        reveal(thread_staged_4k_pages_wf); reveal(thread_staged_2m_pages_wf); reveal(thread_staged_1g_pages_wf);
        broadcast use vstd::set_lib::lemma_set_empty_equivalency_len;
        pre.ctn_mp.typed_lock_map_aligned_write_at(pre_lctx.container_lock_map(), pre_lctx.thread_id(), ctn_ptr);
    };
    assert(container_kill_retire_wf(post.ctn_mp, post.allc_4k_mp, post.allc_2m_mp, post.allc_1g_mp)) by { reveal(container_kill_retire_wf); };
    assert(post.memory_management_inv()) by { memory_management_inv_preserved_for_container_invariant_fields(pre, post); };
    assert(container_process_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_process_wf); };
    assert(process_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(process_kill_mark_wf); };
    assert(container_kill_mark_wf(post.ctn_mp, post.prc_mp)) by { reveal(container_kill_mark_wf); reveal(LockedMap::typed_lock_map_aligned); };
    assert(cpu_set_kill_mark_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp)) by { reveal(cpu_set_kill_mark_wf); };
    assert(thread_zombie_wf(post.ctn_mp, post.prc_mp, post.thrd_mp)) by { reveal(thread_zombie_wf); };
    assert(cpu_own_container_write_owner_wf(post.ctn_mp, post.cpu_arr)) by {
        cpu_own_container_write_owner_wf_preserved_for_own_holds_kept(pre.ctn_mp, post.ctn_mp, pre.cpu_set_mp, pre.cpu_arr, post.cpu_arr);
    };
    assert(post.process_management_inv()) by { process_management_inv_preserved_for_container_invariant_fields(pre, post); };
    assert(cpu_dirty_map_wf(post.ctn_mp, post.cpu_set_mp, post.prc_mp, post.cpu_arr, post.cpu_tlb, post.pcid_needflush)) by { cpu_dirty_map_wf_preserved_for_container_invariant_fields(pre, post); };
}
} // verus!

// ---- locker_unlocker_quota_4k.rs ----
verus! {
impl KernelK {
    pub fn wlock_allocator_quota_4k(&mut self, alloc_ptr_4k: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_4k_mp.dom().contains(alloc_ptr_4k),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_4k_mp: final(self).allc_4k_mp, ..*old(self) }),
            final(self).allc_4k_mp.unchanged_except(&old(self).allc_4k_mp, alloc_ptr_4k),
            final(self).allc_4k_mp.perms_wf(),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).wf(),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs,
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota, final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota, old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id(), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::AllocatorQuota(PageSize::SZ4k, alloc_ptr_4k), TypedHeldLock { lock_id: final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id(), mode: TypedLockMode::Write }),
    {
        proof {
            allocator_objects_wf_implies_map_perms_wf(old(self).allc_4k_mp);
            allocator_objects_wf_at(old(self).allc_4k_mp, alloc_ptr_4k);
            assert(old(lctx).lock_id_acyclic(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id())) by { allocator_acquire_conditions_implies_lock_id_acyclic(*old(self), *old(lctx), old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id()); };
        }
        assert(!self.allc_4k_mp.spec_index(alloc_ptr_4k).quota.locked_by_thread(lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        let ret = self.allc_4k_mp.wlock_quota(alloc_ptr_4k, Tracked(&mut *lctx), Ghost(PageSize::SZ4k));
        proof {
            assert(self.allc_4k_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
            assert(self.allc_4k_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
            assert(self.allc_4k_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_4k_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp)) by { allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp, alloc_ptr_4k); };
            allocator_4k_lock_op_eof(*old(self), *self, alloc_ptr_4k);
        }
        ret
    }

    pub fn wunlock_allocator_quota_4k(&mut self, alloc_ptr_4k: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_4k_mp.dom().contains(alloc_ptr_4k),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).allocator_quota_4k_lock_map(), alloc_ptr_4k, TypedLockMode::Write),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_4k_mp: final(self).allc_4k_mp, ..*old(self) }),
            final(self).allc_4k_mp.unchanged_except(&old(self).allc_4k_mp, alloc_ptr_4k),
            final(self).allc_4k_mp.perms_wf(),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).wf(),
            !final(lctx).allocator_quota_4k_lock_map().dom().contains(alloc_ptr_4k),
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).cpu_caches,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).global_pool,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).owning_ctn,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).total_free_pgs,
            // `unlock_ensures` owns the Acquire -> Release phase transition.
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id() == old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id(),
            wunlock_ensures(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota, final(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota),
            typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::AllocatorQuota(PageSize::SZ4k, alloc_ptr_4k)),
    {
        proof {
            assert(old(self).allc_4k_mp.perms_wf() && old(self).allc_4k_mp.spec_index(alloc_ptr_4k).inv()) by { allocator_objects_wf_implies_map_perms_wf(old(self).allc_4k_mp); allocator_objects_wf_at(old(self).allc_4k_mp, alloc_ptr_4k); };
            assert(old(lctx).lock_entry_contains(old(self).allc_4k_mp.spec_index(alloc_ptr_4k).quota.lock_id(), KernelObjId::AllocatorQuota(PageSize::SZ4k, alloc_ptr_4k))) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        }
        assert(self.allc_4k_mp.spec_index(alloc_ptr_4k).quota.wlocked_by(&*lctx)) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        self.allc_4k_mp.wunlock_quota(alloc_ptr_4k, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ4k));
        proof {
            assert(allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp)) by { allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_4k_mp, self.allc_4k_mp, alloc_ptr_4k); };
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            allocator_4k_lock_op_eof(*old(self), *self, alloc_ptr_4k);
        }
    }
}
} // verus!

// ---- locker_unlocker_quota_2m.rs ----
verus! {
impl KernelK {
    pub fn wlock_allocator_quota_2m(&mut self, alloc_ptr_2m: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_2m_mp.dom().contains(alloc_ptr_2m),
            old(lctx).lock_phase() is Acquire,
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)] old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            forall|held_page: PageIndex| #![trigger old(lctx).page_lock_map().dom().contains(held_page)] old(lctx).page_lock_map().dom().contains(held_page) ==> old(self).pg_arr.spec_index(held_page).view().view().orders_below_allocator_locks(),
            old(lctx).allocator_quota_4k_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_2m_lock_map().dom().is_empty(),
            old(lctx).allocator_quota_1g_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_2m_mp: final(self).allc_2m_mp, ..*old(self) }),
            final(self).allc_2m_mp.unchanged_except(&old(self).allc_2m_mp, alloc_ptr_2m),
            final(self).allc_2m_mp.perms_wf(),
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).wf(),
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).total_free_pgs == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).total_free_pgs,
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota, final(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota, old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id(), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::AllocatorQuota(PageSize::SZ2m, alloc_ptr_2m), TypedHeldLock { lock_id: final(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id(), mode: TypedLockMode::Write }),
    {
        proof {
            allocator_objects_wf_implies_map_perms_wf(old(self).allc_2m_mp);
            allocator_objects_wf_at(old(self).allc_2m_mp, alloc_ptr_2m);
            assert(old(lctx).lock_id_acyclic(old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id())) by { allocator_acquire_conditions_implies_lock_id_acyclic(*old(self), *old(lctx), old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id()); };
        }
        assert(!self.allc_2m_mp.spec_index(alloc_ptr_2m).quota.locked_by_thread(lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        let ret = self.allc_2m_mp.wlock_quota(alloc_ptr_2m, Tracked(&mut *lctx), Ghost(PageSize::SZ2m));
        proof {
            assert(self.allc_2m_mp.typed_quota_lock_map_aligned(lctx.allocator_quota_2m_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
            assert(self.allc_2m_mp.typed_cache_lock_map_aligned(lctx.allocator_cache_2m_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_cache_lock_map_aligned); };
            assert(self.allc_2m_mp.typed_global_pool_lock_map_aligned(lctx.allocator_global_pool_2m_lock_map(), lctx.thread_id())) by { reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(allocator_invariant_fields_unchanged(old(self).allc_2m_mp, self.allc_2m_mp)) by { allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_2m_mp, self.allc_2m_mp, alloc_ptr_2m); };
            allocator_2m_lock_op_eof(*old(self), *self, alloc_ptr_2m);
        }
        ret
    }

    pub fn wunlock_allocator_quota_2m(&mut self, alloc_ptr_2m: RwLockPageAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).allc_2m_mp.dom().contains(alloc_ptr_2m),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).allocator_quota_2m_lock_map(), alloc_ptr_2m, TypedLockMode::Write),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { allc_2m_mp: final(self).allc_2m_mp, ..*old(self) }),
            final(self).allc_2m_mp.unchanged_except(&old(self).allc_2m_mp, alloc_ptr_2m),
            final(self).allc_2m_mp.perms_wf(),
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).wf(),
            !final(lctx).allocator_quota_2m_lock_map().dom().contains(alloc_ptr_2m),
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).cpu_caches,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).global_pool,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).owning_ctn,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).total_free_pgs == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).total_free_pgs,
            // `unlock_ensures` owns the Acquire -> Release phase transition.
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            final(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id() == old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id(),
            wunlock_ensures(old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota, final(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota),
            typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::AllocatorQuota(PageSize::SZ2m, alloc_ptr_2m)),
    {
        proof {
            assert(old(self).allc_2m_mp.perms_wf() && old(self).allc_2m_mp.spec_index(alloc_ptr_2m).inv()) by { allocator_objects_wf_implies_map_perms_wf(old(self).allc_2m_mp); allocator_objects_wf_at(old(self).allc_2m_mp, alloc_ptr_2m); };
            assert(old(lctx).lock_entry_contains(old(self).allc_2m_mp.spec_index(alloc_ptr_2m).quota.lock_id(), KernelObjId::AllocatorQuota(PageSize::SZ2m, alloc_ptr_2m))) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        }
        assert(self.allc_2m_mp.spec_index(alloc_ptr_2m).quota.wlocked_by(&*lctx)) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); };
        self.allc_2m_mp.wunlock_quota(alloc_ptr_2m, Tracked(&mut *lctx), lock_perm, Ghost(PageSize::SZ2m));
        proof {
            assert(allocator_invariant_fields_unchanged(old(self).allc_2m_mp, self.allc_2m_mp)) by { allocator_quota_lock_op_implies_allocator_invariant_fields_unchanged(old(self).allc_2m_mp, self.allc_2m_mp, alloc_ptr_2m); };
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_global_pool_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            allocator_2m_lock_op_eof(*old(self), *self, alloc_ptr_2m);
        }
    }
}
} // verus!
