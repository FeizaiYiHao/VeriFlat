#[cfg(verus_keep_ghost)]
use super::locker_unlocker_pcid_eof::{pcid_allocator_lock_op_eof};
use vstd::prelude::*;
use crate::*;
#[cfg(verus_keep_ghost)]
use crate::kernel::step_boundary_holdings::*;

verus! {
impl KernelK {
    pub fn wlock_pcid_allocator(&mut self, allc_ptr: RwLockPcidAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_allc_mp.dom().contains(allc_ptr),
            old(lctx).kernel_view_locking_state() is Acquire,
            !old(lctx).pcid_allocator_lock_map().dom().contains(allc_ptr),
            ({
                let cpus = old(lctx).cpu_lock_map().dom();
                let ctn_ptr = old(self).pcid_allc_mp.spec_index(allc_ptr).view().owning_container.view();
                let depth = old(self).pcid_allc_mp.spec_index(allc_ptr).view().container_depth.view();
                &&& !cpus.is_empty()
                &&& old(lctx).page_lock_map().dom().is_empty()
                &&& old(lctx).container_lock_map().dom().subset_of(set![ctn_ptr])
                &&& old(lctx).container_lock_map().dom().contains(ctn_ptr) ==> old(self).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth == depth
                &&& (forall|held_process: RwLockProcessPtr|
                    #![trigger old(lctx).process_lock_map().dom().contains(held_process)]
                    old(lctx).process_lock_map().dom().contains(held_process) ==> {
                        &&& old(self).prc_mp.dom().contains(held_process)
                        &&& !old(self).prc_mp.spec_index(held_process).being_killed()
                        &&& old(self).prc_mp.spec_index(held_process).view_rodata().view().owning_container == ctn_ptr
                        &&& old(self).prc_mp.spec_index(held_process).view_rodata().view().container_depth == depth
                    })
                &&& (forall|held_thread: RwLockThreadPtr|
                    #![trigger old(lctx).thread_lock_map().dom().contains(held_thread)]
                    old(lctx).thread_lock_map().dom().contains(held_thread) ==> {
                        &&& old(self).thrd_mp.dom().contains(held_thread)
                        &&& !old(self).thrd_mp.spec_index(held_thread).being_killed()
                        &&& old(self).thrd_mp.spec_index(held_thread).view().state is RUNNING
                        &&& old(self).thrd_mp.spec_index(held_thread).view().owning_container == ctn_ptr
                        &&& old(self).thrd_mp.spec_index(held_thread).view().container_depth == depth
                    })
                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                &&& old(lctx).scheduler_lock_map().dom().is_empty()
                &&& old(lctx).pcid_allocator_lock_map().dom().is_empty()
                &&& old(lctx).cpu_set_lock_map().dom().is_empty()
                &&& old(lctx).pagetable_lock_map().dom().is_empty()
                &&& old(lctx).iommu_table_lock_map().dom().is_empty()
                &&& old(lctx).iommu_root_table_lock_map().dom().is_empty()
                &&& old(lctx).allocator_quota_4k_lock_map().dom().is_empty()
                &&& old(lctx).allocator_cache_4k_lock_map().dom().is_empty()
                &&& old(lctx).allocator_global_pool_4k_lock_map().dom().is_empty()
                &&& old(lctx).allocator_quota_2m_lock_map().dom().is_empty()
                &&& old(lctx).allocator_cache_2m_lock_map().dom().is_empty()
                &&& old(lctx).allocator_global_pool_2m_lock_map().dom().is_empty()
                &&& old(lctx).allocator_quota_1g_lock_map().dom().is_empty()
                &&& old(lctx).allocator_cache_1g_lock_map().dom().is_empty()
                &&& old(lctx).allocator_global_pool_1g_lock_map().dom().is_empty()
                &&& old(lctx).pcid_needflush_lock_map().dom().is_empty()
                &&& old(lctx).cpu_offline_flag_lock_map().dom().is_empty()
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().owning_container == ctn_ptr
                        &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                        &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().container_depth == depth
                    })
            }) || ({
                let cpu = old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
                let allocator = old(self).pcid_allc_mp.spec_index(allc_ptr).view();
                &&& killer_held_context(*old(self), *old(lctx), cpu.current_process->Some_0, cpu.current_thread->Some_0, old(lctx).container_lock_map().dom())
                &&& allocator.owning_container.view() == cpu.owning_container || allocator.container_depth.view() > cpu.container_depth
            }) || ({
                // A killer retiring the marked container that owns the allocator may hold that container's offline request
                // cells, besides its own context, containers it marked, and marked cpu sets.
                let cpu_i = old(lctx).cpu_id();
                let cpu = old(self).cpu_arr.spec_index(cpu_i).view().view().view();
                let allocator = old(self).pcid_allc_mp.spec_index(allc_ptr).view();
                let owner = allocator.owning_container.view();
                &&& index_valid(NUM_CPUS, cpu_i)
                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_i]
                &&& cpu.state is Running
                &&& allocator.container_depth.view() > cpu.container_depth
                &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), owner, TypedLockMode::Write)
                &&& old(self).ctn_mp.spec_index(owner).being_killed()
                &&& forall|p: RwLockProcessPtr| #![trigger old(lctx).process_lock_map().dom().contains(p)] old(lctx).process_lock_map().dom().contains(p) && cpu.current_process != Some(p) ==> old(self).prc_mp.spec_index(p).being_killed()
                &&& forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)] old(lctx).thread_lock_map().dom().contains(t) && cpu.current_thread != Some(t) ==> old(self).thrd_mp.spec_index(t).being_killed()
                &&& forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && c != cpu.owning_container ==> old(self).ctn_mp.spec_index(c).being_killed()
                &&& forall|s: RwLockCpuSetPtr| #![trigger old(lctx).cpu_set_lock_map().dom().contains(s)] old(lctx).cpu_set_lock_map().dom().contains(s) ==> old(self).cpu_set_mp.spec_index(s).being_killed()
                &&& forall|x: (RwLockCpuOfflineFlagsPtr, CpuId)| #![trigger old(lctx).cpu_offline_flag_lock_map().dom().contains(x)] old(lctx).cpu_offline_flag_lock_map().dom().contains(x) ==> x.0 == cpu_offline_flags_ptr(owner)
                &&& old(lctx).page_lock_map().dom().is_empty() && old(lctx).pcid_needflush_lock_map().dom().is_empty() && old(lctx).endpoint_lock_map().dom().is_empty()
                &&& old(lctx).scheduler_lock_map().dom().is_empty() && old(lctx).pcid_allocator_lock_map().dom().is_empty() && old(lctx).pagetable_lock_map().dom().is_empty()
                &&& old(lctx).iommu_table_lock_map().dom().is_empty() && old(lctx).iommu_root_table_lock_map().dom().is_empty()
                &&& old(lctx).holds_no_allocator_locks(PageSize::SZ4k) && old(lctx).holds_no_allocator_locks(PageSize::SZ2m) && old(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            other_threads_holdings_kept(*old(self), *final(self), old(lctx).thread_id()),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_allc_mp: final(self).pcid_allc_mp, ..*old(self) }),
            final(self).pcid_allc_mp.unchanged_except(&old(self).pcid_allc_mp, allc_ptr),
            final(self).pcid_allc_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).kernel_view_locking_state() == old(lctx).kernel_view_locking_state(),
            wlock_ensures(old(self).pcid_allc_mp.spec_index(allc_ptr), final(self).pcid_allc_mp.spec_index(allc_ptr), old(self).pcid_allc_mp.lock_id_by_key(allc_ptr), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::PcidAllocator(allc_ptr), TypedHeldLock { lock_id: final(self).pcid_allc_mp.lock_id_by_key(allc_ptr), mode: TypedLockMode::Write }),
    {
        proof {
            pcid_allocator_perms_wf_implies_map_perms_wf(old(self).pcid_allc_mp);
            pcid_allocator_perms_wf_at(old(self).pcid_allc_mp, allc_ptr);
            assert(old(lctx).lock_id_acyclic(old(self).pcid_allc_mp.lock_id_by_key(allc_ptr))) by {
                let cpu = old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
                if killer_held_context(*old(self), *old(lctx), cpu.current_process->Some_0, cpu.current_thread->Some_0, old(lctx).container_lock_map().dom()) {
                    thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, old(lctx).cpu_id()); process_cpu_wf_at(old(self).prc_mp, old(self).cpu_arr, old(lctx).cpu_id());
                    container_cpu_wf_cpu_at(old(self).ctn_mp, old(self).cpu_set_mp, old(self).cpu_arr, old(lctx).cpu_id());
                    thread_perms_wf_at(old(self).thrd_mp, cpu.current_thread->Some_0); process_thread_wf_thread_at(old(self).prc_mp, old(self).thrd_mp, cpu.current_thread->Some_0);
                    container_process_wf_process_at(old(self).ctn_mp, old(self).prc_mp, cpu.current_process->Some_0);
                    container_pcid_allocator_wf_allocator_at(old(self).ctn_mp, old(self).pcid_allc_mp, allc_ptr); container_pcid_allocator_wf_container_at(old(self).ctn_mp, old(self).pcid_allc_mp, cpu.owning_container);
                } else if index_valid(NUM_CPUS, old(lctx).cpu_id()) && cpu.state is Running {
                    let owner = old(self).pcid_allc_mp.spec_index(allc_ptr).view().owning_container.view();
                    thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, old(lctx).cpu_id()); process_cpu_wf_at(old(self).prc_mp, old(self).cpu_arr, old(lctx).cpu_id());
                    container_cpu_wf_cpu_at(old(self).ctn_mp, old(self).cpu_set_mp, old(self).cpu_arr, old(lctx).cpu_id());
                    thread_perms_wf_at(old(self).thrd_mp, cpu.current_thread->Some_0); process_thread_wf_thread_at(old(self).prc_mp, old(self).thrd_mp, cpu.current_thread->Some_0);
                    container_process_wf_process_at(old(self).ctn_mp, old(self).prc_mp, cpu.current_process->Some_0);
                    container_pcid_allocator_wf_allocator_at(old(self).ctn_mp, old(self).pcid_allc_mp, allc_ptr); container_pcid_allocator_wf_container_at(old(self).ctn_mp, old(self).pcid_allc_mp, owner);
                    container_cpu_offline_flags_wf_container_at(old(self).ctn_mp, old(self).cpu_offline_mp, owner);
                    cpu_offline_flags_wf_implies_perms_wf(old(self).cpu_offline_mp, old(self).cpu_arr); cpu_offline_flags_wf_at(old(self).cpu_offline_mp, old(self).cpu_arr, cpu_offline_flags_ptr(owner));
                }
                reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned);
            };

            assert(!old(self).pcid_allc_mp.spec_index(allc_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).pcid_allc_mp.spec_index(allc_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).pcid_allocator_lock_map().dom().contains(allc_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        let ret = self.pcid_allc_mp.wlock(allc_ptr, Tracked(&mut *lctx), Ghost(KernelObjId::PcidAllocator(allc_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            pcid_allocator_lock_op_eof(*old(self), *self, allc_ptr);
            assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
                kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
                reveal(other_threads_holdings_kept);
            };
        }
        ret
    }

    pub fn wunlock_pcid_allocator(&mut self, allc_ptr: RwLockPcidAllocatorPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).pcid_allc_mp.dom().contains(allc_ptr),
            typed_lock_map_contains_mode(old(lctx).pcid_allocator_lock_map(), allc_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().lock_id() == old(self).pcid_allc_mp.spec_index(allc_ptr).locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            other_threads_holdings_kept(*old(self), *final(self), old(lctx).thread_id()),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, final(self).ep_mp),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { pcid_allc_mp: final(self).pcid_allc_mp, ..*old(self) }),
            final(self).pcid_allc_mp.unchanged_except(&old(self).pcid_allc_mp, allc_ptr),
            final(self).pcid_allc_mp.perms_wf(),
            final(self).pcid_allc_mp.lock_id_by_key(allc_ptr) == old(self).pcid_allc_mp.lock_id_by_key(allc_ptr),
            wunlock_ensures(old(self).pcid_allc_mp.spec_index(allc_ptr), final(self).pcid_allc_mp.spec_index(allc_ptr)),
            final(lctx).kernel_view_locking_state() is Release,
            unlock_ensures(old(lctx), final(lctx), KernelObjId::PcidAllocator(allc_ptr), old(self).pcid_allc_mp.lock_id_by_key(allc_ptr)),
    {
        proof {
            assert(old(self).pcid_allc_mp.perms_wf() && old(self).pcid_allc_mp.spec_index(allc_ptr).inv()) by {
                pcid_allocator_perms_wf_implies_map_perms_wf(old(self).pcid_allc_mp); pcid_allocator_perms_wf_at(old(self).pcid_allc_mp, allc_ptr);
            };
            assert(old(lctx).lock_entry_contains(old(self).pcid_allc_mp.lock_id_by_key(allc_ptr), KernelObjId::PcidAllocator(allc_ptr))) by { reveal(LockedMap::typed_lock_map_aligned); };
        }
        assert(self.pcid_allc_mp.spec_index(allc_ptr).wlocked_by(&*lctx)) by { old(self).pcid_allc_mp.typed_lock_map_aligned_write_at(old(lctx).pcid_allocator_lock_map(), old(lctx).thread_id(), allc_ptr); };
        self.pcid_allc_mp.wunlock(allc_ptr, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::PcidAllocator(allc_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).ep_mp, self.ep_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            pcid_allocator_lock_op_eof(*old(self), *self, allc_ptr);
            assert(other_threads_holdings_kept(*old(self), *self, old(lctx).thread_id())) by {
                kernel_invariant_implies_other_threads_holdings_kept_reflexive(*old(self), old(lctx).thread_id());
                reveal(other_threads_holdings_kept);
            };
        }
    }
}
} // verus!
