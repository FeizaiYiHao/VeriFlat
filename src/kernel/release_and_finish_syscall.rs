use vstd::prelude::*;
use crate::*;
verus! {
    pub proof fn thread_lock_id_preserved_for_typed_maps_unchanged(pre: &KernelK, post: &KernelK, pre_lctx: &LocalContext, post_lctx: &LocalContext, thrd_ptr: RwLockThreadPtr)
        requires
            pre.inv(),
            post.inv(),
            typed_lock_maps_aligned(pre, pre_lctx),
            typed_lock_maps_aligned(post, post_lctx),
            post_lctx.thread_lock_map() == pre_lctx.thread_lock_map(),
            pre_lctx.thread_lock_map().dom().contains(thrd_ptr),
        ensures
            post.thrd_mp.lock_id_by_key(thrd_ptr) == pre.thrd_mp.lock_id_by_key(thrd_ptr),
    {
        assert(post.thrd_mp.lock_id_by_key(thrd_ptr) == post_lctx.thread_lock_map().index(thrd_ptr).lock_id
            && pre.thrd_mp.lock_id_by_key(thrd_ptr) == pre_lctx.thread_lock_map().index(thrd_ptr).lock_id) by {
            thread_objects_wf_implies_map_perms_wf(pre.thrd_mp); thread_objects_wf_implies_map_perms_wf(post.thrd_mp); reveal(LockedMap::typed_lock_map_aligned);
            pre.thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr); post.thrd_mp.perms_wf_implies_lock_id_by_key_at(thrd_ptr);
        };
    }

    pub proof fn no_locks_held_implies_all_objects_unlocked(krnl: &KernelK, lctx: &LocalContext)
        requires
            lctx.no_locks_held(),
            typed_lock_maps_aligned(krnl, lctx),
        ensures
            krnl.all_objects_unlocked(lctx),
    {
        reveal(KernelK::all_objects_unlocked); reveal(LockedArray::typed_lock_map_aligned); reveal(LockedArray2D::typed_lock_map_aligned);
        reveal(LockedMap::typed_lock_map_aligned); reveal(UnLockedMap::typed_quota_lock_map_aligned); reveal(UnLockedMap::typed_cache_lock_map_aligned); reveal(UnLockedMap::typed_flag_lock_map_aligned); reveal(iommu_root_table_typed_lock_map_aligned);
        reveal(UnLockedMap::typed_global_pool_lock_map_aligned); reveal(UnLockedMap::typed_shard_lock_map_aligned); reveal(PcidCountersUnLockedMap::typed_counter_lock_map_aligned);
    }

    /// Write-locks the own cpu at a syscall entry and enters its kernel step; the cpu runs a thread and comes from its trap
    /// path. A cpu a killer marked is not waited for: the call returns at once, the step ends without a user-visible
    /// change, and the syscall returns CpuIdle.
    pub fn wlock_cpu_if_running(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId) -> (ret: Option<Tracked<LockPerm>>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).inv(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
            old(lctx).lock_phase() is Acquire,
            old(lctx).no_locks_held(),
            old(steps).snapshot_k() == *old(krnl),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            (ret is Some) == !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            ret is None ==> {
                &&& final(lctx).lock_phase() is Release
                &&& final(lctx).no_locks_held()
                &&& final(krnl).all_objects_unlocked(final(lctx))
                &&& final(steps).view() == old(steps).view()
                &&& final(steps).snapshot_k() == *final(krnl)
                &&& kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(*old(krnl))
            },
            ret is Some ==> {
                let pre = old(krnl).cpu_arr.spec_index(cpu_id).view();
                let post = final(krnl).cpu_arr.spec_index(cpu_id).view();
                let cpu = post.view().view();
                let perm = ret->Some_0.view();
                &&& *final(steps) == *old(steps)
                &&& final(lctx).lock_phase() is Acquire
                &&& cpu.state is Running
                &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
                &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
                &&& kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp)
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl))
                &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ..*old(krnl) })
                &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
                &&& final(lctx).kernel_call_perm() == Some(cpu_id)
                &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
                &&& final(krnl).cpu_arr.inv()
                &&& cpu == pre.view().view()
                &&& post.view().kernel_call_perm() is None
                &&& post.wlocked_by(final(lctx))
                &&& post.locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: perm.token() }
                &&& post.inv()
                &&& post.view_rodata() == pre.view_rodata()
                &&& post.view_ghost() == Some(cpu_id)
                &&& post.being_killed() == pre.being_killed()
                &&& post.killer_info() == pre.killer_info()
                &&& post.control() == pre.control()
                &&& pre.locked() == false
                &&& perm.state() is WriteLock
                &&& post.locking_thread()->Write_lock_id == perm.token()
                &&& perm.lock_id() == old(krnl).cpu_arr.lock_id_by_index(cpu_id)
                &&& perm.thread_id() == final(lctx).thread_id()
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Cpu(cpu_id), TypedHeldLock { lock_id: final(krnl).cpu_arr.lock_id_by_index(cpu_id), mode: TypedLockMode::Write })
            },
    {
        proof { cpu_op_wf_at(krnl.cpu_op.view().view(), krnl.cpu_arr, cpu_id); }
        let cpu_lock_res = krnl.wlock_own_cpu(cpu_id, Tracked(&mut *lctx));
        if cpu_lock_res.is_none() {
            proof { no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx); enter_kernel_view_release_preserving_lock_alignments(&*krnl, lctx); }
            return None;
        }
        cpu_lock_res
    }

    /// Write-locks the container `ctn_ptr` of the process running on cpu `cpu_id`, which the caller write-locked since the call's
    /// entry state `old(steps).snapshot_k()`, for the process's depth `requested`. The acquisition ends the section: on success
    /// it records the container lock step, and the cpu and the container stay write-locked across the boundary. A killed
    /// container, or a shallower live holder, is reported with nothing changed.
    #[inline(always)]
    pub fn wlock_own_container_and_end_step(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        ctn_ptr: RwLockContainerPtr, requested: LockOwnerId) -> (ret: DynamicWLockResult)
        requires
            old(krnl).inv(),
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(lctx).lock_phase() is Acquire,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom().is_empty(),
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
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            old(steps).snapshot_k().inv(),
            *old(krnl) == (KernelK { cpu_arr: old(krnl).cpu_arr, cpu_op: old(krnl).cpu_op, ..old(steps).snapshot_k() }),
            old(krnl).cpu_arr.entries_unchanged_except(&old(steps).snapshot_k().cpu_arr, cpu_id),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().view().view(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().killer_info() == old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().killer_info(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            old(krnl).cpu_op.view().view() == old(steps).snapshot_k().cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep),
            old(steps).snapshot_k().cpu_op.view().view()[cpu_id as int] is Trap,
            !old(steps).snapshot_k().cpu_arr.spec_index(cpu_id).view().locked(),
            old(krnl).cpu_arr.spec_index(cpu_id).view().wlocked_by(old(lctx)),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
            !old(krnl).cpu_arr.spec_index(cpu_id).view().being_killed(),
            ({
                let cpu = old(krnl).cpu_arr.spec_index(cpu_id).view().view().view();
                &&& cpu.state is Running
                &&& cpu.owning_ctn == ctn_ptr
                &&& cpu.current_prc is Some
                &&& old(krnl).prc_mp.dom().contains(cpu.current_prc->Some_0)
                &&& old(krnl).prc_mp.spec_index(cpu.current_prc->Some_0).view_rodata().view().depth == cpu.prc_depth
                &&& old(krnl).ctn_mp.dom().contains(ctn_ptr)
                &&& old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth == cpu.ctn_depth
                &&& requested == LockOwnerId::Some(cpu.prc_depth)
            }),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            !(ret is Acquired) ==> {
                &&& *final(krnl) == (KernelK { ctn_mp: final(krnl).ctn_mp, ..*old(krnl) })
                &&& final(krnl).ctn_mp.unchanged_except(&old(krnl).ctn_mp, ctn_ptr)
                &&& final(krnl).ctn_mp.spec_index(ctn_ptr) == old(krnl).ctn_mp.spec_index(ctn_ptr)
                &&& kernel_cpu_process_thread_nonlock_fields_unchanged(old(krnl), final(krnl))
                &&& kernel_endpoint_nonlock_fields_unchanged(old(krnl).edp_mp, final(krnl).edp_mp)
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(old(krnl), final(krnl))
                &&& *final(lctx) == *old(lctx)
                &&& *final(steps) == *old(steps)
            },
            ret is Killed ==> old(krnl).ctn_mp.spec_index(ctn_ptr).killer_info() == Some(ret->Killed_0.view()),
            ret is DepthConflict ==> {
                &&& !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed()
                &&& old(krnl).ctn_mp.spec_index(ctn_ptr).write_owner_u() == Some(ret->DepthConflict_observed_owner)
                &&& ret->DepthConflict_observed_owner < requested
            },
            ret is Acquired ==> {
                let snap = old(steps).snapshot_k();
                let old_c = old(krnl).ctn_mp.spec_index(ctn_ptr);
                let new_c = final(krnl).ctn_mp.spec_index(ctn_ptr);
                let old_cpu = old(krnl).cpu_arr.spec_index(cpu_id).view();
                let new_cpu = final(krnl).cpu_arr.spec_index(cpu_id).view();
                let lock_id = dynamic_container_lock_id(ctn_ptr, old_c.view_rodata().view().depth, requested);
                &&& !old_c.being_killed()
                &&& !old_c.locked()
                &&& final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(snap), new_u: final(steps).view().last().new_u })
                &&& container_lock_step_pre(kernel_k_to_kernel_u(snap), cpu_id)
                &&& container_lock_step(kernel_k_to_kernel_u(snap), final(steps).view().last().new_u, cpu_id)
                &&& forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view())
                &&& final(steps).snapshot_k() == *final(krnl)
                &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&final(steps).snapshot_k(), final(krnl))
                &&& kernel_endpoint_nonlock_fields_unchanged(final(steps).snapshot_k().edp_mp, final(krnl).edp_mp)
                &&& kernel_container_nonlock_fields_and_quotas_unchanged(&final(steps).snapshot_k(), final(krnl))
                &&& final(lctx).lock_phase() is Acquire
                &&& typed_lock_maps_inserted(old(lctx), final(lctx), KernelObjId::Container(ctn_ptr), TypedHeldLock { lock_id, mode: TypedLockMode::Write })
                &&& new_cpu.view().view() == old_cpu.view().view()
                &&& new_cpu.view().kernel_call_perm() is None
                &&& new_cpu.locking_thread() == old_cpu.locking_thread()
                &&& new_cpu.being_killed() == old_cpu.being_killed()
                &&& final(krnl).cpu_op.view().view()[cpu_id as int] is InStep
                &&& final(krnl).ctn_mp.dom().contains(ctn_ptr)
                &&& final(krnl).ctn_mp.perms_wf()
                &&& new_c.is_init()
                &&& new_c.view() == old_c.view()
                &&& new_c.view_rodata() == old_c.view_rodata()
                &&& new_c.locking_thread() == RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: ret->Acquired_0.view().token() }
                &&& new_c.control() == LockControl::WriteOwner(requested)
                &&& !new_c.being_killed()
                &&& ret->Acquired_0.view().state() is WriteLock
                &&& ret->Acquired_0.view().lock_id() == lock_id
                &&& ret->Acquired_0.view().thread_id() == final(lctx).thread_id()
                &&& final(krnl).ctn_mp.lock_id_by_key(ctn_ptr) == lock_id
            },
    {
        let res = krnl.wlock_container_unless_killed(ctn_ptr, requested, Tracked(&mut *lctx));
        match res {
            DynamicWLockResult::Acquired(perm) => {
                proof {
                    let snap = steps.snapshot_k();
                    let locked = *krnl;
                    let locked_lctx = *lctx;
                    assert(kernel_cpu_nonlock_fields_unchanged(snap.cpu_arr, locked.cpu_arr) && kernel_container_nonlock_fields_and_quotas_unchanged(&snap, &locked)) by {
                        reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_container_nonlock_fields_and_quotas_unchanged);
                    };
                    lctx_no_thread_locks_implies_cpu_thread_not_wlocked(old(krnl), old(lctx));
                    kernel_cpu_thread_not_wlocked_kept(old(krnl), &snap, cpu_id);
                    kernel_cpu_and_container_write_locked_implies_container_lock_step(&snap, &locked, cpu_id, ctn_ptr);
                    kernel_cpu_projection_at(&snap, cpu_id); kernel_cpu_projection_at(&locked, cpu_id);
                    krnl.kernel_step_boundary_user_view_changed(&mut *lctx, &mut *steps);
                    kernel_step_boundary_framing_implies_held_lock_ids_unchanged(locked, *krnl, locked_lctx);
                    container_objects_wf_implies_map_perms_wf(krnl.ctn_mp); container_objects_wf_at(krnl.ctn_mp, ctn_ptr);
                    assert(locked_lctx.cpu_lock_map().dom().contains(cpu_id) && locked_lctx.container_lock_map().dom().contains(ctn_ptr));
                }
                DynamicWLockResult::Acquired(perm)
            },
            DynamicWLockResult::Killed(killer_info) => DynamicWLockResult::Killed(killer_info),
            DynamicWLockResult::DepthConflict { observed_owner } => DynamicWLockResult::DepthConflict { observed_owner },
        }
    }

    /// Releases the container `ctn_ptr` and then cpu `cpu_id`, both held since the container lock step, with nothing else changed
    /// since the step boundary but, for `process`, a refused lock attempt on that process, and records the container release
    /// step.
    #[inline(always)]
    pub fn release_container_and_cpu_and_end_step(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        ctn_ptr: RwLockContainerPtr, container_lock_perm: Tracked<LockPerm>, cpu_lock_perm: Tracked<LockPerm>, Ghost(process): Ghost<Option<RwLockProcessPtr>>)
        requires
            old(krnl).inv(),
            old(steps).snapshot_k().inv(),
            match process {
                Some(p) => {
                    &&& *old(krnl) == (KernelK { prc_mp: old(krnl).prc_mp, ..old(steps).snapshot_k() })
                    &&& old(krnl).prc_mp.unchanged_except(&old(steps).snapshot_k().prc_mp, p)
                    &&& old(krnl).prc_mp.spec_index(p) == old(steps).snapshot_k().prc_mp.spec_index(p)
                },
                None => old(steps).snapshot_k() == *old(krnl),
            },
            index_valid(NUM_CPUS, cpu_id),
            cpu_id == old(lctx).cpu_id(),
            old(lctx).lock_phase() is Acquire,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom() =~= set![ctn_ptr],
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom().is_empty(),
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
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            typed_lock_map_contains_mode(old(lctx).container_lock_map(), ctn_ptr, TypedLockMode::Write),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            old(krnl).cpu_arr.spec_index(cpu_id).view().wlocked_by(old(lctx)),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().owning_ctn == ctn_ptr,
            old(krnl).ctn_mp.dom().contains(ctn_ptr),
            container_lock_perm.view().state() is WriteLock,
            container_lock_perm.view().thread_id() == old(lctx).thread_id(),
            container_lock_perm.view().token() == old(krnl).ctn_mp.spec_index(ctn_ptr).locking_thread()->Write_lock_id,
            old(krnl).ctn_mp.spec_index(ctn_ptr).wlocked_by(old(lctx)),
            !old(krnl).ctn_mp.spec_index(ctn_ptr).being_killed(),
            old(krnl).ctn_mp.spec_index(ctn_ptr).write_owner_u() is Some,
            !old(krnl).ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().is_empty(),
        ensures
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).lock_phase() is Release,
            final(krnl).inv(),
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(steps).view() == old(steps).view().push(KernelStep { old_u: kernel_k_to_kernel_u(old(steps).snapshot_k()), new_u: kernel_k_to_kernel_u(*final(krnl)) }),
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            container_release_step_pre(kernel_k_to_kernel_u(old(steps).snapshot_k()), cpu_id),
            container_release_step(kernel_k_to_kernel_u(old(steps).snapshot_k()), kernel_k_to_kernel_u(*final(krnl)), cpu_id),
    {
        proof {
            kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &steps.snapshot_k());
            if let Some(p) = process {
                assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by {
                    reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); reveal(kernel_cpu_nonlock_fields_unchanged); reveal(kernel_process_nonlock_fields_unchanged);
                    reveal(kernel_thread_nonlock_fields_unchanged); reveal(kernel_pagetable_nonlock_fields_unchanged);
                };
                assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
            }
        }
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), container_lock_perm);
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), cpu_lock_perm);
        proof {
            assert(krnl.all_objects_unlocked(lctx)) by { no_locks_held_implies_all_objects_unlocked(&*krnl, &*lctx); };
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
        }
    }

    /// Releases the held CPU lock and finishes the syscall.
    pub fn release_cpu_and_finish_syscall(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, cpu_lock_perm: Tracked<LockPerm>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            old(krnl).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == lctx.thread_id(),
            cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom().is_empty(),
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
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ..*old(krnl) }),
            final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id),
            final(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*final(krnl))),
            forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> final(krnl).cpu_arr.spec_index(i).view().view().view() == old(krnl).cpu_arr.spec_index(i).view().view().view(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state)),
            final(lctx).kernel_call_perm() is None,
    {
        assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        proof {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let t = cpu.view().view().current_thrd->Some_0;
            assert(cpu.being_killed() ==> krnl.thrd_mp.spec_index(t).locked_by_thread(lctx.thread_id())) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedArray::typed_lock_map_aligned); };
            assert(!cpu.being_killed()) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedMap::typed_lock_map_aligned); };
        }
        let tracked cpu_lock_perm = cpu_lock_perm.get();
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
        }
    }

    /// As `release_cpu_and_finish_syscall`, for an Idle or Off cpu that keeps its interrupt flag clear: the trap layer
    /// halts it next (`halt_until_interrupt`).
    pub fn release_cpu_and_finish_syscall_for_halt(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, cpu_lock_perm: Tracked<LockPerm>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            old(krnl).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == lctx.thread_id(),
            cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom().is_empty(),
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
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
            !(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running),
            old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Idle ==> own_shard_empty_and_no_offline_request(old(krnl).cpu_arr, old(krnl).sched_mp, old(krnl).cpu_offline_mp, cpu_id),
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, final(krnl).edp_mp),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, ..*old(krnl) }),
            final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id),
            final(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*final(krnl))),
            forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> final(krnl).cpu_arr.spec_index(i).view().view().view() == old(krnl).cpu_arr.spec_index(i).view().view().view(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state)),
            final(krnl).cpu_op.view().interrupts() == old(krnl).cpu_op.view().interrupts(),
            final(krnl).cpu_op.view().halt_decided() == old(krnl).cpu_op.view().halt_decided().update(cpu_id as int, true),
            final(lctx).kernel_call_perm() is None,
    {
        assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        proof {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let t = cpu.view().view().current_thrd->Some_0;
            assert(cpu.being_killed() ==> krnl.thrd_mp.spec_index(t).locked_by_thread(lctx.thread_id())) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedArray::typed_lock_map_aligned); };
            assert(!cpu.being_killed()) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedMap::typed_lock_map_aligned); };
        }
        let tracked cpu_lock_perm = cpu_lock_perm.get();
        krnl.wunlock_own_cpu_for_halt(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
        }
    }

    /// Release process + cpu when the current thread cannot be locked.
    pub fn release_cpu_and_process_and_finish_syscall(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, process_lock_perm: Tracked<LockPerm>, cpu_lock_perm: Tracked<LockPerm>)
        requires
            index_valid(NUM_CPUS, cpu_id),
            old(krnl).inv(),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == lctx.thread_id(),
            cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            process_lock_perm.view().state() is WriteLock,
            process_lock_perm.view().thread_id() == lctx.thread_id(),
            process_lock_perm.view().token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(lctx.process_lock_map(), prc_ptr, TypedLockMode::Write),
            old(krnl).prc_mp.spec_index(prc_ptr).being_killed() == false,
            old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom() =~= set![prc_ptr],
            old(lctx).thread_lock_map().dom().is_empty(),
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
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl)),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, prc_mp: final(krnl).prc_mp, ..*old(krnl) }),
            final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id),
            final(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, prc_ptr),
            final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() is None,
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*final(krnl))),
            forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> final(krnl).cpu_arr.spec_index(i).view().view().view() == old(krnl).cpu_arr.spec_index(i).view().view().view(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state)),
            final(lctx).kernel_call_perm() is None,
    {
        assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        proof {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let t = cpu.view().view().current_thrd->Some_0;
            assert(cpu.being_killed() ==> krnl.thrd_mp.spec_index(t).locked_by_thread(lctx.thread_id())) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedArray::typed_lock_map_aligned); };
            assert(!cpu.being_killed()) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedMap::typed_lock_map_aligned); };
        }
        let tracked process_lock_perm = process_lock_perm.get();
        let tracked cpu_lock_perm = cpu_lock_perm.get();
        krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
        }
    }
    /// Release thread + cpu on an IPC rejection; the IPC path takes no process lock.
    pub fn release_cpu_and_thread_and_finish_syscall(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        thrd_ptr: RwLockThreadPtr, thread_lock_perm: Tracked<LockPerm>, cpu_lock_perm: Tracked<LockPerm>,
    )
        requires
            index_valid(NUM_CPUS, cpu_id),
            old(krnl).inv(),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            !(old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
            !(old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            thread_lock_perm.view().state() is WriteLock,
            thread_lock_perm.view().thread_id() == old(lctx).thread_id(),
            thread_lock_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom().is_empty(),
            old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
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
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl)),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) }),
            final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id),
            final(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            final(krnl).cpu_arr.spec_index(cpu_id).value.being_killed() == old(krnl).cpu_arr.spec_index(cpu_id).value.being_killed(),
            final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
            final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*final(krnl))),
            forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> final(krnl).cpu_arr.spec_index(i).view().view().view() == old(krnl).cpu_arr.spec_index(i).view().view().view(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(krnl).edp_mp == old(krnl).edp_mp,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state)),
            final(lctx).kernel_call_perm() is None,
    {
        assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        proof {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let t = cpu.view().view().current_thrd->Some_0;
            assert(cpu.being_killed() ==> krnl.thrd_mp.spec_index(t).locked_by_thread(lctx.thread_id())) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedArray::typed_lock_map_aligned); };
            assert(!cpu.being_killed()) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedMap::typed_lock_map_aligned); };
        }
        let tracked thread_lock_perm = thread_lock_perm.get();
        let tracked cpu_lock_perm = cpu_lock_perm.get();
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
        }
    }
    pub fn release_cpu_and_process_and_thread_and_finish_syscall(
        krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId,
        prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, thread_lock_perm: Tracked<LockPerm>, process_lock_perm: Tracked<LockPerm>,
        cpu_lock_perm: Tracked<LockPerm>,
    )
        requires
            index_valid(NUM_CPUS, cpu_id),
            old(krnl).inv(),
            old(krnl).prc_mp.dom().contains(prc_ptr),
            old(krnl).thrd_mp.dom().contains(thrd_ptr),
            !(old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is IPC_TRANSIT),
            !(old(krnl).thrd_mp.spec_index(thrd_ptr).view().state is KILLED),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), old(krnl)),
            kernel_endpoint_nonlock_fields_unchanged(old(steps).snapshot_k().edp_mp, old(krnl).edp_mp),
            old(krnl).irt.view().owners() == old(steps).snapshot_k().irt.view().owners(),
            old(krnl).irt.view().iommu_roots() == old(steps).snapshot_k().irt.view().iommu_roots(),
            old(krnl).cpu_tlb.view() == old(steps).snapshot_k().cpu_tlb.view(),
            old(krnl).iommu_tlb.view() == old(steps).snapshot_k().iommu_tlb.view(),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), old(krnl)),
            cpu_lock_perm.view().state() is WriteLock,
            cpu_lock_perm.view().thread_id() == old(lctx).thread_id(),
            cpu_lock_perm.view().token() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write),
            process_lock_perm.view().state() is WriteLock,
            process_lock_perm.view().thread_id() == old(lctx).thread_id(),
            process_lock_perm.view().token() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).process_lock_map(), prc_ptr, TypedLockMode::Write),
            old(krnl).prc_mp.spec_index(prc_ptr).being_killed() == false,
            old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Running || old(krnl).prc_mp.spec_index(prc_ptr).view().state.view() is Zombie,
            thread_lock_perm.view().state() is WriteLock,
            thread_lock_perm.view().thread_id() == old(lctx).thread_id(),
            thread_lock_perm.view().token() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread()->Write_lock_id,
            typed_lock_map_contains_mode(old(lctx).thread_lock_map(), thrd_ptr, TypedLockMode::Write),
            old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == false,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().free_quota_pending_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().temp_alloc_empty(),
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().reserved_pcid.view() is None,
            old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
            !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
            old(lctx).page_lock_map().dom().is_empty(),
            old(lctx).cpu_lock_map().dom() =~= set![cpu_id],
            old(lctx).container_lock_map().dom().is_empty(),
            old(lctx).process_lock_map().dom() =~= set![prc_ptr],
            old(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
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
            old(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
            old(lctx).pcid_needflush_lock_map().dom().is_empty(),
            typed_lock_maps_aligned(old(krnl), old(lctx)),
            cpu_id == old(lctx).cpu_id(),
            old(krnl).cpu_op.view().view()[cpu_id as int] is InStep,
        ensures
            forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
            kernel_cpu_process_thread_nonlock_fields_unchanged(&old(steps).snapshot_k(), final(krnl)),
            kernel_container_nonlock_fields_and_quotas_unchanged(&old(steps).snapshot_k(), final(krnl)),
            *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) }),
            final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id),
            final(krnl).cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
            final(krnl).prc_mp.unchanged_except(&old(krnl).prc_mp, prc_ptr),
            final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() is None,
            final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, thrd_ptr),
            final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
            old(steps).snapshot_u() == kernel_k_to_kernel_u(old(steps).snapshot_k()),
            final(steps).view() == record_u_change(old(steps).view(), old(steps).snapshot_u(), kernel_k_to_kernel_u(*final(krnl))),
            forall|i: CpuId| #![trigger final(krnl).cpu_arr.spec_index(i)] index_valid(NUM_CPUS, i) ==> final(krnl).cpu_arr.spec_index(i).view().view().view() == old(krnl).cpu_arr.spec_index(i).view().view().view(),
            final(lctx).cpu_id() == old(lctx).cpu_id(),
            final(lctx).thread_id() == old(lctx).thread_id(),
            final(krnl).inv(),
            final(lctx).lock_phase() is Release,
            typed_lock_maps_aligned(final(krnl), final(lctx)),
            final(krnl).edp_mp == old(krnl).edp_mp,
            final(lctx).no_locks_held(),
            final(krnl).all_objects_unlocked(final(lctx)),
            final(steps).snapshot_k() == *final(krnl),
            final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, cpu_op_after_step(old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state)),
            final(lctx).kernel_call_perm() is None,
    {
        assert(old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, old(krnl).cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(old(krnl).cpu_hw_cr3_pcid, old(krnl).cpu_arr, old(krnl).pcid_needflush, old(krnl).cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        proof {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).view();
            let t = cpu.view().view().current_thrd->Some_0;
            assert(cpu.being_killed() ==> krnl.thrd_mp.spec_index(t).locked_by_thread(lctx.thread_id())) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedArray::typed_lock_map_aligned); };
            assert(!cpu.being_killed()) by { thread_cpu_wf_killed_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); reveal(LockedMap::typed_lock_map_aligned); };
        }
        let tracked thread_lock_perm = thread_lock_perm.get();
        let tracked process_lock_perm = process_lock_perm.get();
        let tracked cpu_lock_perm = cpu_lock_perm.get();
        krnl.wunlock_thread(thrd_ptr, Tracked(&mut *lctx), Tracked(thread_lock_perm));
        krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_lock_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_lock_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&steps.snapshot_k(), &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_nonlock_fields_unchanged(&*krnl, &*lctx);
        }
    }
}
