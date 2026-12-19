#[cfg(verus_keep_ghost)]
use super::locker_unlocker_thread_eof::{wlock_thread_eof, mark_thread_kill_eof, wunlock_thread_eof, set_thread_syscall_progress_eof, set_thread_pager_endpoint_index_eof};
use vstd::prelude::*;
use crate::*;

verus! {
impl KernelK {
    /// Common acquisition after a state wrapper has derived the lock order; not a public locker.
    fn wlock_thread_unless_killed(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            !old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            old(lctx).lock_phase() is Acquire,
            !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() ==> old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr)),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            ret is None ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed()
                &&& final(self).thrd_mp.spec_index(thrd_ptr) == old(self).thrd_mp.spec_index(thrd_ptr)
                &&& typed_lock_maps_unchanged(old(lctx), final(lctx))
            },
            ret is Some ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false
                &&& wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view())
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
                &&& !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp);
            thread_objects_wf_at(old(self).thrd_mp, thrd_ptr);
            assert(!old(self).thrd_mp.spec_index(thrd_ptr).locked_by_thread(old(lctx).thread_id())) by {
                if old(self).thrd_mp.spec_index(thrd_ptr).locked_by_thread(old(lctx).thread_id()) {
                    assert(old(lctx).thread_lock_map().dom().contains(thrd_ptr)) by { reveal(LockedMap::typed_lock_map_aligned); };
                }
            };
        }
        let res = self.thrd_mp.wlock_unless_killed(thrd_ptr, Tracked(&mut *lctx), Ghost(KernelObjId::Thread(thrd_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by {
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
            };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            wlock_thread_eof(*old(self), *self, thrd_ptr, *lctx, res);
        }
        res
    }

    /// Locks the RUNNING thread of a held cpu (the syscall entry locking its own current thread).
    pub fn wlock_current_running_thread_unless_killed(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            !old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            old(lctx).lock_phase() is Acquire,
            ({
                let cpus = old(lctx).cpu_lock_map().dom();
                let thread = old(self).thrd_mp.spec_index(thrd_ptr).view();
                let cpu_id = thread.state->RUNNING_cpu_id;
                let containers = old(lctx).container_lock_map().dom();
                &&& thread.state is RUNNING
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                    })
                &&& cpus.contains(cpu_id)
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().owning_ctn == thread.owning_ctn
                        &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().current_prc == Some(thread.owning_prc)
                        &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().ctn_depth == thread.ctn_depth
                        &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().prc_depth == thread.prc_depth
                    })
                &&& old(lctx).process_lock_map().dom().contains(thread.owning_prc) ==> {
                    &&& old(self).prc_mp.spec_index(thread.owning_prc).view_rodata().view().ctn_depth == thread.ctn_depth
                    &&& old(self).prc_mp.spec_index(thread.owning_prc).view_rodata().view().depth == thread.prc_depth
                }
                &&& forall|f: RwLockCpuOfflineFlagsPtr, i: CpuId| #![trigger old(lctx).cpu_offline_flag_lock_map().dom().contains((f, i))] old(lctx).cpu_offline_flag_lock_map().dom().contains((f, i))
                    ==> old(self).cpu_offline_mp.spec_index(f).flags.spec_index(i).view().view().ctn_depth.view() < thread.ctn_depth
                &&& old(lctx).page_lock_map().dom().is_empty()
                &&& old(lctx).process_lock_map().dom().subset_of(set![thread.owning_prc])
                &&& old(lctx).thread_lock_map().dom().is_empty()
                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                &&& old(lctx).scheduler_lock_map().dom().is_empty()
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
                &&& containers.subset_of(set![thread.owning_ctn])
                &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
                &&& old(lctx).pcid_allocator_lock_map().dom().is_empty()
            }),
            !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() ==> typed_lock_map_ids_lt(old(lctx).container_lock_map(), LockId {
                ctn_owner: old(self).thrd_mp.spec_index(thrd_ptr).container_depth(), prc_owner: old(self).thrd_mp.spec_index(thrd_ptr).process_depth(),
                major: old(self).thrd_mp.spec_index(thrd_ptr).view().current_lock_major(), minor: old(self).thrd_mp.spec_index(thrd_ptr).view().lock_minor_prefix().push(thrd_ptr) }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            ret is None ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed()
                &&& final(self).thrd_mp.spec_index(thrd_ptr) == old(self).thrd_mp.spec_index(thrd_ptr)
                &&& typed_lock_maps_unchanged(old(lctx), final(lctx))
            },
            ret is Some ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false
                &&& wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view())
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
                &&& !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            if !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() {
                assert(old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr))) by {
                    reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                    thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp); old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr);
                };
            }
        }
        self.wlock_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx))
    }

    /// Locks a SCHEDULED thread of the held cpu's container under its write-held scheduler (schedule next, rebalance and
    /// orphan pull); the cpu's current process and thread and cpu sets may be held too.
    pub fn wlock_scheduled_thread_unless_killed(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            !old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            old(lctx).lock_phase() is Acquire,
            ({
                let cpus = old(lctx).cpu_lock_map().dom();
                let thread = old(self).thrd_mp.spec_index(thrd_ptr).view();
                let cpu_id = old(lctx).cpu_id();
                let cpu = old(self).cpu_arr.spec_index(cpu_id).view().view().view();
                let sched_ptr = old(self).ctn_mp.spec_index(thread.owning_ctn).view_rodata().view().sched_ptr;
                &&& thread.state is SCHEDULED
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                    })
                &&& index_valid(NUM_CPUS, cpu_id)
                &&& cpus =~= set![cpu_id]
                &&& typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
                &&& cpu.owning_ctn == thread.owning_ctn
                &&& forall|held: (RwLockSchedulerPtr, CpuId)| #![trigger old(lctx).scheduler_lock_map().dom().contains(held)]
                    old(lctx).scheduler_lock_map().dom().contains(held) ==> held.0 == sched_ptr
                &&& typed_lock_map_contains_mode(old(lctx).scheduler_lock_map(), (sched_ptr, thread.state->SCHEDULED_cpu_id), TypedLockMode::Write)
                &&& old(lctx).process_lock_map().dom().subset_of(match cpu.current_prc { Some(ptr) => set![ptr], None => Set::empty() })
                &&& old(lctx).thread_lock_map().dom().subset_of(match cpu.current_thrd { Some(ptr) => set![ptr], None => Set::empty() })
                &&& old(lctx).page_lock_map().dom().is_empty()
                &&& old(lctx).container_lock_map().dom().is_empty()
                &&& old(lctx).cpu_offline_flag_lock_map().dom().is_empty()
                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
                &&& old(lctx).pcid_allocator_lock_map().dom().is_empty()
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
            }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            ret is None ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed()
                &&& final(self).thrd_mp.spec_index(thrd_ptr) == old(self).thrd_mp.spec_index(thrd_ptr)
                &&& typed_lock_maps_unchanged(old(lctx), final(lctx))
            },
            ret is Some ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false
                &&& wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view())
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
                &&& !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            if !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() {
                assert(old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr))) by {
                    let cpu_id = old(lctx).cpu_id();
                    let cpu = old(self).cpu_arr.spec_index(cpu_id).view().view().view();
                    let target_thread = old(self).thrd_mp.spec_index(thrd_ptr).view();
                    cpu_array_wf_at(old(self).cpu_arr, old(self).dflt_pt.view(), cpu_id); thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, cpu_id);
                    process_cpu_wf_at(old(self).prc_mp, old(self).cpu_arr, cpu_id); container_cpu_wf_cpu_at(old(self).ctn_mp, old(self).cpu_set_mp, old(self).cpu_arr, cpu_id);
                    process_thread_wf_thread_at(old(self).prc_mp, old(self).thrd_mp, thrd_ptr); container_process_wf_process_at(old(self).ctn_mp, old(self).prc_mp, target_thread.owning_prc);
                    if index_valid(NUM_CPUS, cpu_id) && cpu.state is Running { thread_objects_wf_at(old(self).thrd_mp, cpu.current_thrd->Some_0); process_thread_wf_thread_at(old(self).prc_mp, old(self).thrd_mp, cpu.current_thrd->Some_0); }
                    if cpu.current_prc is Some { container_process_wf_process_at(old(self).ctn_mp, old(self).prc_mp, cpu.current_prc->Some_0); }
                    reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(UnLockedMap::typed_shard_lock_map_aligned);
                    thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp); old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr);
                    reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                };
            }
        }
        self.wlock_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx))
    }

    /// Locks the reply-waiting (or dangling) caller of the held RUNNING callee (ipc reply, thread-exit caller wake).
    pub fn wlock_reply_waiting_caller_unless_killed(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            !old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            old(lctx).lock_phase() is Acquire,
            ({
                let cpus = old(lctx).cpu_lock_map().dom();
                let thread = old(self).thrd_mp.spec_index(thrd_ptr).view();
                let callee_ptr = thread.callee->Some_0;
                let callee = old(self).thrd_mp.spec_index(callee_ptr).view();
                &&& thread.state.is_reply_waiting()
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                    })
                &&& thread.callee is Some
                &&& old(self).thrd_mp.dom().contains(callee_ptr)
                &&& callee.state is RUNNING
                &&& cpus =~= set![callee.state->RUNNING_cpu_id]
                &&& old(lctx).thread_lock_map().dom() =~= set![callee_ptr]
                &&& old(lctx).endpoint_lock_map().dom().is_empty()
                &&& old(lctx).page_lock_map().dom().is_empty()
                &&& old(lctx).container_lock_map().dom().subset_of(set![callee.owning_ctn])
                &&& old(lctx).process_lock_map().dom().subset_of(set![callee.owning_prc])
                &&& old(lctx).scheduler_lock_map().dom().is_empty()
                &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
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
            }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            ret is None ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed()
                &&& final(self).thrd_mp.spec_index(thrd_ptr) == old(self).thrd_mp.spec_index(thrd_ptr)
                &&& typed_lock_maps_unchanged(old(lctx), final(lctx))
            },
            ret is Some ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false
                &&& wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view())
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
                &&& !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            if !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() {
                assert(old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr))) by {
                    reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                    thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp); old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr);
                };
            }
        }
        self.wlock_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx))
    }

    /// Locks the ipc rendezvous peer blocked on the held endpoint, while holding only the RUNNING current thread.
    pub fn wlock_endpoint_waiting_peer_unless_killed(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            !old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            old(lctx).lock_phase() is Acquire,
            ({
                let cpus = old(lctx).cpu_lock_map().dom();
                let thread = old(self).thrd_mp.spec_index(thrd_ptr).view();
                &&& (forall|held_cpu_id: CpuId|
                    #![trigger cpus.contains(held_cpu_id)]
                    cpus.contains(held_cpu_id) ==> {
                        &&& index_valid(NUM_CPUS, held_cpu_id)
                        &&& !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off)
                    })
                &&& thread.state.is_endpoint_waiting()
                &&& thread.blocking_edp_ptr is Some
                &&& old(lctx).process_lock_map().dom().len() <= 1
                &&& !old(lctx).thread_lock_map().dom().is_empty()
                &&& forall|current_thrd_ptr: RwLockThreadPtr|
                    #![trigger old(lctx).thread_lock_map().dom().contains(current_thrd_ptr)]
                    old(lctx).thread_lock_map().dom().contains(current_thrd_ptr) ==> {
                        let current_thread = old(self).thrd_mp.spec_index(current_thrd_ptr).view();
                        &&& current_thrd_ptr != thrd_ptr
                        &&& current_thread.state is RUNNING
                        &&& cpus.contains(current_thread.state->RUNNING_cpu_id)
                        &&& (forall|held_cpu_id: CpuId|
                            #![trigger cpus.contains(held_cpu_id)]
                            cpus.contains(held_cpu_id) ==> {
                                &&& index_valid(NUM_CPUS, held_cpu_id)
                                &&& old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().owning_ctn == current_thread.owning_ctn
                            })
                        &&& old(lctx).page_lock_map().dom().is_empty()
                        &&& old(lctx).container_lock_map().dom().is_empty()
                        &&& old(lctx).thread_lock_map().dom() =~= set![current_thrd_ptr]
                        &&& old(lctx).endpoint_lock_map().dom() =~= set![thread.blocking_edp_ptr->Some_0]
                        &&& old(lctx).scheduler_lock_map().dom().is_empty()
                        &&& old(lctx).pcid_counter_lock_map().dom().is_empty()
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
            }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            ret is None ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed()
                &&& final(self).thrd_mp.spec_index(thrd_ptr) == old(self).thrd_mp.spec_index(thrd_ptr)
                &&& typed_lock_maps_unchanged(old(lctx), final(lctx))
            },
            ret is Some ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false
                &&& wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view())
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
                &&& !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            if !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() {
                assert(old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr))) by {
                    reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                    thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp); old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr);
                };
            }
        }
        self.wlock_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx))
    }

    /// Locks a kill victim: a thread of a deeper container or of a deeper process of the killer's container.
    pub fn wlock_kill_victim_thread(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            !old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            old(lctx).lock_phase() is Acquire,
            killer_any_thread_lock_context(*old(self), *old(lctx), thrd_ptr, old(lctx).container_lock_map().dom()),
            !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() ==> typed_lock_map_ids_lt(old(lctx).container_lock_map(), LockId {
                ctn_owner: old(self).thrd_mp.spec_index(thrd_ptr).container_depth(), prc_owner: old(self).thrd_mp.spec_index(thrd_ptr).process_depth(),
                major: old(self).thrd_mp.spec_index(thrd_ptr).view().current_lock_major(), minor: old(self).thrd_mp.spec_index(thrd_ptr).view().lock_minor_prefix().push(thrd_ptr) }),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            ret is None ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed()
                &&& final(self).thrd_mp.spec_index(thrd_ptr) == old(self).thrd_mp.spec_index(thrd_ptr)
                &&& typed_lock_maps_unchanged(old(lctx), final(lctx))
            },
            ret is Some ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false
                &&& wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view())
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
                &&& !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            if !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() {
                assert(old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr))) by {
                    let cpu_id = old(lctx).cpu_id();
                    let cpu = old(self).cpu_arr.spec_index(cpu_id).view().view().view();
                    thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, cpu_id); process_cpu_wf_at(old(self).prc_mp, old(self).cpu_arr, cpu_id);
                    container_cpu_wf_cpu_at(old(self).ctn_mp, old(self).cpu_set_mp, old(self).cpu_arr, cpu_id);
                    thread_objects_wf_at(old(self).thrd_mp, cpu.current_thrd->Some_0); process_thread_wf_thread_at(old(self).prc_mp, old(self).thrd_mp, cpu.current_thrd->Some_0);
                    process_thread_wf_ctn_depth_at(old(self).ctn_mp, old(self).prc_mp, old(self).thrd_mp, old(self).thrd_mp.spec_index(cpu.current_thrd->Some_0).view().owning_prc, cpu.current_thrd->Some_0);
                    container_process_wf_process_at(old(self).ctn_mp, old(self).prc_mp, cpu.current_prc->Some_0);
                    reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                    thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp); old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr);
                };
            }
        }
        self.wlock_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx))
    }

    /// Locks the reply-waiting caller next in a killed thread's dangling chain while reclaiming it.
    pub fn wlock_killed_chain_caller(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            !old(lctx).thread_lock_map().dom().contains(thrd_ptr),
            old(lctx).lock_phase() is Acquire,
            old(self).thrd_mp.spec_index(thrd_ptr).view().state.is_reply_waiting(),
            killed_thread_reclaim_lock_context(*old(self), *old(lctx)),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            ret is None ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed()
                &&& final(self).thrd_mp.spec_index(thrd_ptr) == old(self).thrd_mp.spec_index(thrd_ptr)
                &&& typed_lock_maps_unchanged(old(lctx), final(lctx))
            },
            ret is Some ==> {
                &&& old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false
                &&& wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view())
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty()
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None
                &&& final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None
                &&& !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write })
            },
    {
        proof {
            if !old(self).thrd_mp.spec_index(thrd_ptr).being_killed() {
                assert(old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr))) by {
                    thread_cpu_wf_cpu_at(old(self).thrd_mp, old(self).cpu_arr, old(lctx).cpu_id());
                    reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                    thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp); old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr);
                };
            }
        }
        self.wlock_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx))
    }

    /// Locks the caller of the held kill victim `victim_ptr`, a thread waiting for a reply: a live caller or a dangling thread.
    pub fn wlock_kill_victim_caller(&mut self, victim_ptr: RwLockThreadPtr, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>) -> (ret: Option<Tracked<LockPerm>>)
        requires
            old(self).inv(),
            old(lctx).lock_phase() is Acquire,
            typed_lock_maps_aligned(old(self), old(lctx)),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), victim_ptr, TypedLockMode::Write),
            old(self).thrd_mp.spec_index(victim_ptr).view().state is WAITING_REPLY,
            old(self).thrd_mp.spec_index(victim_ptr).view().caller == Some(thrd_ptr),
            forall|t: RwLockThreadPtr| #![trigger old(lctx).thread_lock_map().dom().contains(t)]
                old(lctx).thread_lock_map().dom().contains(t) ==> t == victim_ptr || old(self).thrd_mp.spec_index(t).view().state is RUNNING,
            forall|held_cpu_id: CpuId| #![trigger old(lctx).cpu_lock_map().dom().contains(held_cpu_id)]
                old(lctx).cpu_lock_map().dom().contains(held_cpu_id) ==> !(old(self).cpu_arr.spec_index(held_cpu_id).view().view().view().state is Off),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).endpoint_lock_map().dom().is_empty(),
            old(lctx).scheduler_lock_map().dom().is_empty(),
            old(lctx).pcid_counter_lock_map().dom().is_empty(),
            old(lctx).pcid_allocator_lock_map().dom().is_empty(),
            old(lctx).cpu_set_lock_map().dom().is_empty(),
            old(lctx).pagetable_lock_map().dom().is_empty(),
            old(lctx).pagetable_window_lock_map().dom().is_empty(),
            old(lctx).iommu_table_lock_map().dom().is_empty(),
            old(lctx).iommu_root_table_lock_map().dom().is_empty(),
            old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
            old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
            old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        ensures
            ret is Some,
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() == old(lctx).lock_phase(),
            old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            wlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), final(lctx), ret.unwrap().view()),
            final(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            final(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            final(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            final(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !final(self).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write }),
    {
        proof {
            let victim = old(self).thrd_mp.spec_index(victim_ptr).view();
            let caller = old(self).thrd_mp.spec_index(thrd_ptr).view();
            old(self).thrd_mp.typed_lock_map_aligned_write_at(old(lctx).thread_lock_map(), old(lctx).thread_id(), victim_ptr);
            thread_caller_callee_wf_at(old(self).thrd_mp, victim_ptr); thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp);
            thread_objects_wf_at(old(self).thrd_mp, thrd_ptr); process_thread_wf_killed_thread_at(old(self).prc_mp, old(self).thrd_mp, thrd_ptr);
            call_depth_lock_rank_deeper_implies_ranked_lock_minor_lt(victim.call_depth.view(), caller.call_depth.view(), victim_ptr, thrd_ptr);
            assert(victim.lock_minor_prefix() == call_depth_lock_rank(victim.call_depth.view()) && caller.lock_minor_prefix() == call_depth_lock_rank(caller.call_depth.view())) by {
                reveal(<Thread as LockMajorTrait>::lock_minor_prefix);
            };
            assert(old(lctx).lock_id_acyclic(old(self).thrd_mp.lock_id_by_key(thrd_ptr))) by {
                reveal(LocalContext::lock_id_acyclic); reveal(pagetable_window_typed_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedMap::typed_lock_map_aligned);
                old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr); old(self).thrd_mp.perms_wf_implies_lock_id_by_key_at(victim_ptr);
            };
        }
        self.wlock_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx))
    }

    /// Mark a thread of a process the killer marked and holds; the killer already write-holds the thread. A marked
    /// thread is held by whoever holds its marked owner, and the held entry moves to the sunk id.
    pub fn mark_thread_kill(&mut self, thrd_ptr: RwLockThreadPtr, prc_ptr: RwLockProcessPtr, Ghost(killer_info): Ghost<KillerInfo>, Tracked(lctx): Tracked<&mut LocalContext>)
        requires
            old(self).inv(),
            old(self).prc_mp.dom().contains(prc_ptr),
            old(self).prc_mp.spec_index(prc_ptr).being_killed(),
            typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
            old(self).prc_mp.spec_index(prc_ptr).view().owned_thrds.view().contains(thrd_ptr),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            !old(self).thrd_mp.spec_index(thrd_ptr).being_killed(),
            !old(self).thrd_mp.spec_index(thrd_ptr).view().state.is_reply_waiting(),
            !(old(self).thrd_mp.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
            old(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(lctx).lock_phase() is Release,
            final(self).inv(),
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(self).thrd_mp.spec_index(thrd_ptr).being_killed(),
            final(self).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(self).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            final(self).thrd_mp.spec_index(thrd_ptr).view() == old(self).thrd_mp.spec_index(thrd_ptr).view(),
            final(self).thrd_mp.lock_id_by_key(thrd_ptr) == (LockId { ctn_owner: LockOwnerId::Min, prc_owner: LockOwnerId::Min, major: KILLED_LOCK_MAJOR, minor: seq![thrd_ptr] }),
            typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), TypedHeldLock { lock_id: final(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write }),
    {
        proof {
            assert(old(self).thrd_mp.dom().contains(thrd_ptr)) by { process_thread_wf_process_at(old(self).prc_mp, old(self).thrd_mp, prc_ptr, thrd_ptr); process_thread_wf_ctn_depth_at(old(self).ctn_mp, old(self).prc_mp, old(self).thrd_mp, prc_ptr, thrd_ptr); };
            thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp);
            thread_objects_wf_at(old(self).thrd_mp, thrd_ptr);
            old(self).prc_mp.typed_lock_map_aligned_write_at(old(lctx).process_lock_map(), old(lctx).thread_id(), prc_ptr);
            old(self).thrd_mp.typed_lock_map_aligned_write_at(old(lctx).thread_lock_map(), old(lctx).thread_id(), thrd_ptr);
            assert(old(lctx).lock_entry_contains(old(self).thrd_mp.lock_id_by_key(thrd_ptr), KernelObjId::Thread(thrd_ptr))) by {
                old(self).thrd_mp.typed_lock_map_aligned_write_at(old(lctx).thread_lock_map(), old(lctx).thread_id(), thrd_ptr);
            };
        }
        self.thrd_mp.mark_kill(thrd_ptr, Tracked(&*lctx), Ghost(killer_info));
        proof {
            let entry = TypedHeldLock { lock_id: old(self).thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write };
            lctx.update_lock_id(KernelObjId::Thread(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr), self.thrd_mp.lock_id_by_key(thrd_ptr));
            map_insert_twice_implies_eq_last_insert(old(lctx).thread_lock_map(), thrd_ptr, entry, TypedHeldLock { lock_id: self.thrd_mp.lock_id_by_key(thrd_ptr), mode: TypedLockMode::Write });
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            mark_thread_kill_eof(*old(self), *self, *old(lctx), thrd_ptr, prc_ptr);
        }
    }

    /// Companion of the thread write-lock for the unlock side. Wraps
    /// `LockedMap::wunlock` for `thrd_mp` and re-establishes `inv()`. Only
    /// the targeted `thrd_mp` entry's lock state moves; every thread
    /// payload view, every other entry, and every other KernelK field is
    /// byte-equal pre/post — so the conservation folds transport by
    /// byte-equality (thread payloads unchanged).
    ///
    /// The pending-clean protocol: the thread must be `free_quota_pending_empty`
    /// before releasing the write lock, because once unlocked the global
    /// invariant `thread_free_quota_pending_empty_unless_wlocked` demands it.
    /// A freshly-created thread satisfies this (its pendings are all zero).
    pub fn wunlock_thread(&mut self, thrd_ptr: RwLockThreadPtr, Tracked(lctx): Tracked<&mut LocalContext>, lock_perm: Tracked<LockPerm>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            old(self).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            !(old(self).thrd_mp.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
            !(old(self).thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == old(lctx).thread_id(),
            lock_perm.view().token() == old(self).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            // The pending-clean protocol: pendings must be flushed before
            // releasing the write lock (see doc comment above).
            old(self).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            old(self).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            old(self).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            old(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !old(self).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            typed_lock_maps_aligned(old(self), old(lctx)),
        ensures
            // ---- Kernel-wide invariant re-established ----
            final(self).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), final(self)),
            kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, final(self).edp_mp),
            kernel_container_nonlock_fields_and_quotas_unchanged(old(self), final(self)),
            // ---- Every held lock still matches lctx (thread now released) ----
            typed_lock_maps_aligned(final(self), final(lctx)),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            // ---- thrd_mp: only the targeted entry's lock state changed (now unlocked) ----
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.perms_wf(),
            final(self).thrd_mp.lock_id_by_key(thrd_ptr) == old(self).thrd_mp.lock_id_by_key(thrd_ptr),
            forall|t: RwLockThreadPtr| #![trigger old(self).thrd_mp.lock_id_by_key(t)] #![trigger final(self).thrd_mp.lock_id_by_key(t)]
                old(self).thrd_mp.dom().contains(t) && t != thrd_ptr ==> final(self).thrd_mp.lock_id_by_key(t) == old(self).thrd_mp.lock_id_by_key(t),
            wunlock_ensures(old(self).thrd_mp.spec_index(thrd_ptr), final(self).thrd_mp.spec_index(thrd_ptr)),
            // ---- LocalContext: lock dropped; thread preserved ----
            // Do not restate `lock_phase() == old`: see the NOTE on `LockedArray::wunlock` (lock_array.rs).
            final(lctx).lock_phase() is Release,
            unlock_ensures(old(lctx), final(lctx), KernelObjId::Thread(thrd_ptr), old(self).thrd_mp.lock_id_by_key(thrd_ptr)),
    {
        proof {
            assert(old(self).thrd_mp.perms_wf() && old(self).thrd_mp.spec_index(thrd_ptr).inv()) by { thread_objects_wf_implies_map_perms_wf(old(self).thrd_mp); thread_objects_wf_at(old(self).thrd_mp, thrd_ptr); };
            assert(old(lctx).lock_entry_contains(old(self).thrd_mp.lock_id_by_key(thrd_ptr), KernelObjId::Thread(thrd_ptr))) by {
                old(self).thrd_mp.typed_lock_map_aligned_write_at(old(lctx).thread_lock_map(), old(lctx).thread_id(), thrd_ptr);
            };
        }
        assert(self.thrd_mp.spec_index(thrd_ptr).wlocked_by(&*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
        self.thrd_mp.wunlock(thrd_ptr, Tracked(&mut *lctx), lock_perm, Ghost(KernelObjId::Thread(thrd_ptr)));
        proof {
            assert(typed_lock_maps_aligned(self, &*lctx)) by { reveal(LockedMap::typed_lock_map_aligned); };
            assert(kernel_endpoint_nonlock_fields_unchanged(old(self).edp_mp, self.edp_mp)) by { reveal(kernel_endpoint_nonlock_fields_unchanged); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(old(self), self)) by {
                broadcast use group_kernel_cpu_process_thread_nonlock_fields_unchanged_transitive;
                reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_thread_nonlock_fields_unchanged);
            };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(old(self), self)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            assert(self.inv()) by { reveal(LockedMap::typed_lock_map_aligned); wunlock_thread_eof(*old(self), *self, thrd_ptr, old(lctx).thread_id()); };
        }
    }

    /// Record the running syscall's progress on its write-locked thread; it keeps naming a peer in transit with the thread.
    pub fn set_thread_syscall_progress(&mut self, thrd_ptr: RwLockThreadPtr, progress: Ghost<Option<SyscallProgress>>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == lctx.thread_id(),
            lock_perm.view().token() == old(self).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), lctx),
            progress.view() is Some ==> old(self).thrd_mp.spec_index(thrd_ptr).view().state is RUNNING || old(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is Some,
            progress_peer_of(progress.view()) == progress_peer_of(old(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view())
                || (progress_peer_of(old(self).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()) matches Some(peer_ptr) ==> !(old(self).thrd_mp.spec_index(peer_ptr).view().state matches ThreadState::IPC_TRANSIT { partner, .. } && partner == thrd_ptr)),
        ensures
            final(self).inv(),
            typed_lock_maps_aligned(final(self), lctx),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: progress, ..old(self).thrd_mp.spec_index(thrd_ptr).view() }),
            final(self).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(self).thrd_mp.spec_index(thrd_ptr).view_ghost(),
            final(self).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(self).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            final(self).thrd_mp.spec_index(thrd_ptr).being_killed() == old(self).thrd_mp.spec_index(thrd_ptr).being_killed(),
            final(self).thrd_mp.lock_id_by_key(thrd_ptr) == old(self).thrd_mp.lock_id_by_key(thrd_ptr),
    {
        assert(self.thrd_mp.perms_wf() && self.thrd_mp.spec_index(thrd_ptr).is_init()) by { thread_objects_wf_implies_map_perms_wf(self.thrd_mp); thread_objects_wf_at(self.thrd_mp, thrd_ptr); };
        {
            let thread = self.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
            thread.syscall_progress = progress;
        }
        proof {
            assert(typed_lock_maps_aligned(self, lctx) && self.thrd_mp.lock_id_by_key(thrd_ptr) == old(self).thrd_mp.lock_id_by_key(thrd_ptr)) by { lock_id_fields_eq_implies_eq(); reveal(<Thread as LockMajorTrait>::lock_minor_prefix); };
            set_thread_syscall_progress_eof(*old(self), *self, *lctx, thrd_ptr, progress);
        }
    }

    /// Names descriptor slot `pager_endpoint_index` (or none) as the pager endpoint of the write-held thread `thrd_ptr`.
    pub fn set_thread_pager_endpoint_index(&mut self, thrd_ptr: RwLockThreadPtr, pager_endpoint_index: Option<EndpointIdx>, Tracked(lctx): Tracked<&LocalContext>, lock_perm: Tracked<&LockPerm>)
        requires
            old(self).inv(),
            old(self).thrd_mp.dom().contains(thrd_ptr),
            typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            lock_perm.view().state() is WriteLock,
            lock_perm.view().thread_id() == lctx.thread_id(),
            lock_perm.view().token() == old(self).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_maps_aligned(old(self), lctx),
            pager_endpoint_index matches Some(i) ==> edp_idx_valid(i),
        ensures
            final(self).inv(),
            typed_lock_maps_aligned(final(self), lctx),
            *final(self) == (KernelK { thrd_mp: final(self).thrd_mp, ..*old(self) }),
            final(self).thrd_mp.unchanged_except(&old(self).thrd_mp, thrd_ptr),
            final(self).thrd_mp.spec_index(thrd_ptr).view() == (Thread { pager_edp_idx: pager_endpoint_index, ..old(self).thrd_mp.spec_index(thrd_ptr).view() }),
            final(self).thrd_mp.spec_index(thrd_ptr).view_ghost() == old(self).thrd_mp.spec_index(thrd_ptr).view_ghost(),
            final(self).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(self).thrd_mp.spec_index(thrd_ptr).locking_thread(),
            final(self).thrd_mp.spec_index(thrd_ptr).being_killed() == old(self).thrd_mp.spec_index(thrd_ptr).being_killed(),
            final(self).thrd_mp.lock_id_by_key(thrd_ptr) == old(self).thrd_mp.lock_id_by_key(thrd_ptr),
    {
        assert(self.thrd_mp.perms_wf() && self.thrd_mp.spec_index(thrd_ptr).is_init()) by { thread_objects_wf_implies_map_perms_wf(self.thrd_mp); thread_objects_wf_at(self.thrd_mp, thrd_ptr); };
        {
            let thread = self.thrd_mp.borrow_mut_typed(thrd_ptr, Ghost(lctx.thread_lock_map()), Tracked(lctx), lock_perm);
            thread.pager_edp_idx = pager_endpoint_index;
        }
        proof {
            assert(self.thrd_mp.lock_id_by_key(thrd_ptr) == old(self).thrd_mp.lock_id_by_key(thrd_ptr)) by { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); };
            set_thread_pager_endpoint_index_eof(*old(self), *self, *lctx, thrd_ptr, pager_endpoint_index);
        }
    }
}
} // verus!
