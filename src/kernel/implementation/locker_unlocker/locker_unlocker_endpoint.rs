#[cfg(verus_keep_ghost)]
use super::locker_unlocker_endpoint_eof::{endpoint_lock_op_eof};
use vstd::prelude::*;
use crate::*;

verus! {
impl KernelK {
    pub fn wlock_endpoint(&mut self, edp_ptr: RwLockEndpointPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).edp_mp.dom().contains(edp_ptr),
            !old(lctx).endpoint_lock_map().dom().contains(edp_ptr),
            old(lctx).lock_phase() is Acquire,
            ({
                let cpus = old(lctx).cpu_lock_map().dom();
                let processes = old(lctx).process_lock_map().dom();
                &&& !cpus.is_empty()
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                    })
                &&& processes.len() <= 1
                &&& forall|cpu_id: CpuId|
                    #![trigger old(lctx).cpu_lock_map().dom().contains(cpu_id)]
                    cpus.contains(cpu_id) ==> {
                        let cpu = old(self).cpu_arr.spec_index(cpu_id).view().view();
                        let current_thrd_ptr = cpu.current_thread()->Some_0;
                        let threads = old(lctx).thread_lock_map().dom();
                        &&& cpu.current_thread() is Some
                        &&& old(self).thrd_mp.dom().contains(current_thrd_ptr)
                        &&& old(self).thrd_mp.spec_index(current_thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
                        &&& {
                            ||| {
                                &&& old(lctx).page_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                                &&& old(lctx).container_lock_map().dom().is_empty()
                                &&& old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr]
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
                            }
                            ||| {
                                &&& cpu.current_process() is Some
                                &&& old(lctx).page_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                                &&& old(lctx).container_lock_map().dom().is_empty()
                                &&& old(lctx).process_lock_map().dom() =~= set![cpu.current_process()->Some_0]
                                &&& old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr]
                                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                                &&& old(lctx).scheduler_lock_map().dom().is_empty()
                                &&& old(lctx).pcid_allocator_lock_map().dom() =~= set![old(self).ctn_mp.spec_index(cpu.owning_container()).view_rodata().view().pcid_allc_ptr]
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
                            }
                            ||| {
                                &&& cpu.current_process() is Some
                                &&& old(lctx).page_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                                &&& old(lctx).container_lock_map().dom() =~= set![cpu.owning_container()]
                                &&& old(lctx).process_lock_map().dom() =~= set![cpu.current_process()->Some_0]
                                &&& old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr]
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
                            }
                            ||| {
                                &&& old(lctx).page_lock_map().dom().is_empty()
                                &&& old(lctx).cpu_lock_map().dom() =~= set![cpu_id]
                                &&& old(lctx).container_lock_map().dom().is_empty()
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
                                &&& threads.contains(current_thrd_ptr)
                                &&& threads.len() == 2
                                &&& forall|peer_thrd_ptr: RwLockThreadPtr|
                                    #![trigger old(lctx).thread_lock_map().dom().contains(peer_thrd_ptr)]
                                    threads.contains(peer_thrd_ptr) && peer_thrd_ptr != current_thrd_ptr ==> old(self).thrd_mp.spec_index(peer_thrd_ptr).view().state is IPC_TRANSIT
                            }
                        }
                    }
            } || {
                let cpu = old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
                killer_held_context(*old(self), *old(lctx), cpu.current_prc->Some_0, cpu.current_thrd->Some_0, old(lctx).container_lock_map().dom())
            } || killed_thread_reclaim_lock_context(*old(self), *old(lctx))),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { edp_mp: final(self).edp_mp, ..*old(self) }),
            final(self).edp_mp.unchanged_except(&old(self).edp_mp, edp_ptr),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            wlock_ensures(old(self).edp_mp.spec_index(edp_ptr), final(self).edp_mp.spec_index(edp_ptr), old(self).edp_mp.lock_id_by_key(edp_ptr), final(lctx), ret.view()),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Endpoint(edp_ptr), TypedHeldLock { lock_id: final(self).edp_mp.lock_id_by_key(edp_ptr), mode: TypedLockMode::Write }),
    {
        proof {
            endpoint_objects_wf_implies_map_perms_wf(old(self).edp_mp);
            endpoint_objects_wf_at(old(self).edp_mp, edp_ptr);
            assert(old(lctx).lock_id_acyclic(old(self).edp_mp.lock_id_by_key(edp_ptr))) by {
                reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                old(self).edp_mp.perms_wf_implies_lock_id_by_key_at(edp_ptr);
                let cpu = old(self).cpu_arr.spec_index(old(lctx).cpu_id()).view().view().view();
                if killer_held_context(*old(self), *old(lctx), cpu.current_prc->Some_0, cpu.current_thrd->Some_0, old(lctx).container_lock_map().dom())
                    || killed_thread_reclaim_lock_context(*old(self), *old(lctx)) {
                    thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, old(lctx).cpu_id());
                }
            };
            assert(!old(self).edp_mp.spec_index(edp_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).edp_mp.spec_index(edp_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).endpoint_lock_map().dom().contains(edp_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        assert(wlock_requires(self.edp_mp.spec_index(edp_ptr), &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
        let ret = self.edp_mp.wlock(edp_ptr, Tracked(&mut *lctx), Ghost(KernelObjId::Endpoint(edp_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            endpoint_lock_op_eof(*old(self), *self, edp_ptr);
        }
        ret
    }

    pub fn wunlock_endpoint(&mut self, edp_ptr: RwLockEndpointPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).edp_mp.dom().contains(edp_ptr),
            typed_lock_map_contains_mode(old(lctx).endpoint_lock_map(), edp_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).edp_mp.spec_index(edp_ptr).locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { edp_mp: final(self).edp_mp, ..*old(self) }),
            final(self).edp_mp.unchanged_except(&old(self).edp_mp, edp_ptr),
            final(self).edp_mp.lock_id_by_key(edp_ptr) == old(self).edp_mp.lock_id_by_key(edp_ptr),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            wunlock_ensures(old(self).edp_mp.spec_index(edp_ptr), final(self).edp_mp.spec_index(edp_ptr)),
            typed_lock_maps_removed(old(lctx), final(lctx), KernelObjId::Endpoint(edp_ptr)),
    {
        proof {
            assert(old(self).edp_mp.perms_wf() && old(self).edp_mp.spec_index(edp_ptr).inv()) by { endpoint_objects_wf_implies_map_perms_wf(old(self).edp_mp); endpoint_objects_wf_at(old(self).edp_mp, edp_ptr); };
            assert(old(lctx).lock_entry_contains(old(self).edp_mp.lock_id_by_key(edp_ptr), KernelObjId::Endpoint(edp_ptr))) by {
                old(self).edp_mp.typed_lock_map_aligned_write_at(old(lctx).endpoint_lock_map(), old(lctx).thread_id(), edp_ptr);
            };
        }
        assert(self.edp_mp.spec_index(edp_ptr).wlocked_by(&*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
        self.edp_mp.wunlock(edp_ptr, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::Endpoint(edp_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by { broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            endpoint_lock_op_eof(*old(self), *self, edp_ptr);
        }
    }
}
} // verus!
