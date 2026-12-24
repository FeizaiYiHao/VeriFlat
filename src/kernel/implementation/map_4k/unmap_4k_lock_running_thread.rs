use vstd::prelude::*;
use crate::*;

verus! {
pub struct Unmap4kLocked {
    pub ctn_ptr: RwLockContainerPtr, pub prc_ptr: RwLockProcessPtr, pub thrd_ptr: RwLockThreadPtr,
    pub cpu_lock_perm: Tracked<LockPerm>, pub ctn_lock_perm: Tracked<LockPerm>, pub prc_lock_perm: Tracked<LockPerm>, pub thrd_lock_perm: Tracked<LockPerm>,
}

pub struct Unmap4kThreadLocked {
    pub prc_ptr: RwLockProcessPtr, pub thrd_ptr: RwLockThreadPtr, pub cpu_lock_perm: Tracked<LockPerm>, pub thrd_lock_perm: Tracked<LockPerm>,
}

/// Write-locks cpu `cpu_id` and its container for `syscall_iommu_unmap_4k`, ending the section with the container lock step, then
/// the running thread's process and the thread. An idle or killed cpu, a killed container, or a shallower holder of the container
/// is rejected with no step and the reason stated on the entry state; a zombie container or a killed process or thread is rejected
/// after the lock step with every lock released, the release step recorded, and the reason stated on the state the second section
/// started from, which the ghost result names. Otherwise returns the four locks held.
pub fn unmap_4k_lock_running_thread(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId)
    -> (ret: (Result<Unmap4kLocked, RetValueType>, Ghost<KernelK>))
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
        old(steps).view().len() == 0,
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ret.0 is Err ==> ({
            let r = ret.0->Err_0;
            let mid = ret.1@;
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = old(krnl).thrd_mp.spec_index(thrd_ptr);
            let container = old(krnl).ctn_mp.spec_index(thread.view().owning_ctn);
            let process = old(krnl).prc_mp.spec_index(thread.view().owning_prc);
            let held_container = mid.ctn_mp.spec_index(thread.view().owning_ctn);
            let mid_process = mid.prc_mp.spec_index(thread.view().owning_prc);
            let before_lock = r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict;
            let trace = final(steps).view();
            &&& r is CpuIdle || r is ErrorContainerKilled || r is ErrorContainerLockOrderConflict || r is ErrorContainerZombie || r is ErrorProcessKilled || r is ErrorThreadKilled
            &&& !(r is Success)
            &&& r is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(r is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_thrd is Some
            &&& !(r is CpuIdle) ==> old(krnl).thrd_mp.dom().contains(thrd_ptr) && old(krnl).prc_mp.dom().contains(thread.view().owning_prc) && old(krnl).ctn_mp.dom().contains(thread.view().owning_ctn)
            &&& r is ErrorContainerKilled ==> container.being_killed()
            &&& r is ErrorContainerLockOrderConflict ==> !container.being_killed() && container.write_owner_u() is Some && container.write_owner_u()->Some_0 < LockOwnerId::Some(process.view_rodata().view().depth)
            &&& !before_lock ==> !container.being_killed() && container.write_owner_u() is None
            &&& !before_lock ==> mid.thrd_mp.dom().contains(thrd_ptr) && mid.prc_mp.dom().contains(thread.view().owning_prc) && mid.ctn_mp.dom().contains(thread.view().owning_ctn)
            &&& r is ErrorContainerZombie ==> held_container.view().zombie
            &&& r is ErrorProcessKilled ==> !held_container.view().zombie && mid_process.being_killed()
            &&& r is ErrorThreadKilled ==> !held_container.view().zombie && !mid_process.being_killed() && mid.thrd_mp.spec_index(thrd_ptr).being_killed()
            &&& final(lctx).lock_phase() is Release
            &&& final(lctx).no_locks_held()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& before_lock ==> final(steps).view() == old(steps).view() && mid == *old(krnl)
            &&& !before_lock ==> {
                &&& trace.len() == 2
                &&& trace[0].old_u == kernel_k_to_kernel_u(*old(krnl))
                &&& container_lock_step_pre(trace[0].old_u, cpu_id)
                &&& container_lock_step(trace[0].old_u, trace[0].new_u, cpu_id)
                &&& trace[1].old_u == kernel_k_to_kernel_u(mid)
                &&& container_release_step_pre(trace[1].old_u, cpu_id)
                &&& container_release_step(trace[1].old_u, trace[1].new_u, cpu_id)
            }
        }),
        ret.0 is Ok ==> ({
            let e = ret.0->Ok_0;
            let mid = ret.1@;
            let old_cpu = old(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu_lock = final(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu = cpu_lock.view().view();
            let thread = final(krnl).thrd_mp.spec_index(e.thrd_ptr).view();
            let trace = final(steps).view();
            &&& final(steps).snapshot_k() == mid
            &&& mid.inv()
            &&& trace.len() == 1
            &&& trace[0].old_u == kernel_k_to_kernel_u(*old(krnl))
            &&& container_lock_step_pre(trace[0].old_u, cpu_id)
            &&& container_lock_step(trace[0].old_u, trace[0].new_u, cpu_id)
            &&& final(lctx).lock_phase() is Acquire
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom() =~= set![e.ctn_ptr]
            &&& final(lctx).process_lock_map().dom() =~= set![e.prc_ptr]
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thrd_ptr]
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_lock_map().dom().is_empty()
            &&& final(lctx).iommu_table_lock_map().dom().is_empty()
            &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ2m)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).container_lock_map(), e.ctn_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).process_lock_map(), e.prc_ptr, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thrd_ptr, TypedLockMode::Write)
            &&& !old_cpu.locked()
            &&& cpu_lock.locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.cpu_lock_perm.view().token() })
            &&& cpu == old_cpu.view().view() && cpu_lock.view().kernel_call_perm() is None
            &&& cpu_lock.being_killed() == old_cpu.being_killed()
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& !old(krnl).ctn_mp.spec_index(e.ctn_ptr).locked()
            &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.ctn_lock_perm.view().token() })
            &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).write_owner_u() == Some(LockOwnerId::Some(final(krnl).prc_mp.spec_index(e.prc_ptr).view_rodata().view().depth))
            &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).view() == old(krnl).ctn_mp.spec_index(e.ctn_ptr).view()
            &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).view_rodata() == old(krnl).ctn_mp.spec_index(e.ctn_ptr).view_rodata()
            &&& final(krnl).ctn_mp.spec_index(e.ctn_ptr).being_killed() == old(krnl).ctn_mp.spec_index(e.ctn_ptr).being_killed()
            &&& e.ctn_lock_perm.view().state() is WriteLock
            &&& e.ctn_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& wlock_ensures(mid.prc_mp.spec_index(e.prc_ptr), final(krnl).prc_mp.spec_index(e.prc_ptr), mid.prc_mp.lock_id_by_key(e.prc_ptr), final(lctx), e.prc_lock_perm.view())
            &&& wlock_ensures(mid.thrd_mp.spec_index(e.thrd_ptr), final(krnl).thrd_mp.spec_index(e.thrd_ptr), mid.thrd_mp.lock_id_by_key(e.thrd_ptr), final(lctx), e.thrd_lock_perm.view())
            &&& cpu.state is Running && !cpu_lock.being_killed()
            &&& cpu.current_prc == Some(e.prc_ptr) && cpu.current_thrd == Some(e.thrd_ptr) && cpu.owning_ctn == e.ctn_ptr
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& final(krnl).ctn_mp.dom().contains(e.ctn_ptr) && !final(krnl).ctn_mp.spec_index(e.ctn_ptr).being_killed() && !final(krnl).ctn_mp.spec_index(e.ctn_ptr).view().zombie
            &&& !final(krnl).ctn_mp.spec_index(e.ctn_ptr).view_ghost().owned_prcs.view().is_empty()
            &&& final(krnl).prc_mp.dom().contains(e.prc_ptr) && !final(krnl).prc_mp.spec_index(e.prc_ptr).being_killed() && !final(krnl).prc_mp.spec_index(e.prc_ptr).view().zombie
            &&& final(krnl).thrd_mp.dom().contains(e.thrd_ptr) && !final(krnl).thrd_mp.spec_index(e.thrd_ptr).being_killed()
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.prc_ptr && thread.owning_ctn == e.ctn_ptr
            &&& thread.syscall_progress.view() is None && thread.free_quota_pending_empty() && thread.temp_alloc_empty()
            &&& thread.reserved_pcid.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.thrd_ptr).view().exited.view()
            &&& final(krnl).prc_mp.spec_index(e.prc_ptr).view().state.view() is Running
            &&& old(krnl).thrd_mp.dom().contains(e.thrd_ptr) && old(krnl).prc_mp.dom().contains(e.prc_ptr) && old(krnl).ctn_mp.dom().contains(e.ctn_ptr)
            &&& old(krnl).thrd_mp.spec_index(e.thrd_ptr).view().owning_prc == e.prc_ptr && old(krnl).thrd_mp.spec_index(e.thrd_ptr).view().owning_ctn == e.ctn_ptr
            &&& mid.cpu_op.view().view()[cpu_id as int] is InStep
            &&& *final(krnl) == (KernelK { prc_mp: final(krnl).prc_mp, thrd_mp: final(krnl).thrd_mp, ..mid })
            &&& final(krnl).prc_mp.unchanged_except(&mid.prc_mp, e.prc_ptr)
            &&& final(krnl).thrd_mp.unchanged_except(&mid.thrd_mp, e.thrd_ptr)
            &&& kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, final(krnl))
            &&& kernel_endpoint_nonlock_fields_unchanged(mid.edp_mp, final(krnl).edp_mp)
            &&& kernel_container_nonlock_fields_and_quotas_unchanged(&mid, final(krnl))
        }),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        return (Err(RetValueType::CpuIdle), Ghost(*old(krnl)));
    }
    let Tracked(cpu_perm) = cpu_lock_res.unwrap();
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view();
        &&& cpu.current_process() is Some
        &&& cpu.current_thread() is Some
        &&& krnl.ctn_mp.dom().contains(cpu.owning_container())
        &&& krnl.prc_mp.dom().contains(cpu.current_process().unwrap())
        &&& krnl.thrd_mp.dom().contains(cpu.current_thread().unwrap())
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().owning_prc == cpu.current_process().unwrap()
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().owning_ctn == cpu.owning_container()
        &&& krnl.ctn_mp.spec_index(cpu.owning_container()).view_rodata().view().depth == cpu.view().ctn_depth
        &&& krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view_rodata().view().depth == cpu.view().prc_depth
    }) by {
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
        container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, cpu.current_thrd.unwrap()); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
    };
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_perm));
    let prc_ptr = cpu.current_process().unwrap();
    let thrd_ptr = cpu.current_thread().unwrap();
    let ctn_ptr = cpu.owning_container();
    let requested = LockOwnerId::Some(cpu.process_depth());
    let container_res = wlock_own_container_and_end_step(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, ctn_ptr, requested);
    let Tracked(container_perm) = match container_res {
        DynamicWLockResult::Acquired(perm) => perm,
        DynamicWLockResult::Killed(_) => {
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(ctn_ptr), None, None, None, None, None);
            }
            return (Err(RetValueType::ErrorContainerKilled), Ghost(*old(krnl)));
        },
        DynamicWLockResult::DepthConflict { .. } => {
            krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
            proof {
                steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, Some(ctn_ptr), None, None, None, None, None);
            }
            return (Err(RetValueType::ErrorContainerLockOrderConflict), Ghost(*old(krnl)));
        },
    };
    let ghost mid = *krnl;
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
        &&& krnl.prc_mp.dom().contains(prc_ptr)
        &&& krnl.thrd_mp.dom().contains(thrd_ptr)
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().owning_ctn == ctn_ptr
        &&& krnl.ctn_mp.spec_index(ctn_ptr).view_ghost().owned_prcs.view().contains(prc_ptr)
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn == ctn_ptr
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id })
        &&& krnl.prc_mp.spec_index(prc_ptr).view().owned_thrds.view().len() != 0
        &&& !krnl.prc_mp.spec_index(prc_ptr).view().zombie
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().ctn_depth == cpu.ctn_depth
        &&& krnl.prc_mp.spec_index(prc_ptr).view_rodata().view().depth == cpu.prc_depth
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().ctn_depth == cpu.ctn_depth
        &&& krnl.thrd_mp.spec_index(thrd_ptr).view().prc_depth == cpu.prc_depth
    }) by {
        container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
        container_process_wf_container_at(krnl.ctn_mp, krnl.prc_mp, ctn_ptr, prc_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
        process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc, thrd_ptr);
        process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, prc_ptr);
    };
    let container = krnl.ctn_mp.borrow_typed(ctn_ptr, Ghost(lctx.container_lock_map()), Tracked(&*lctx), Tracked(&container_perm));
    if container.zombie {
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
        }
        return (Err(RetValueType::ErrorContainerZombie), Ghost(mid));
    }
    assert(!krnl.prc_mp.spec_index(prc_ptr).being_killed() ==> typed_lock_map_ids_lt(lctx.container_lock_map(), LockId {
        ctn_owner: krnl.prc_mp.spec_index(prc_ptr).container_depth(), prc_owner: krnl.prc_mp.spec_index(prc_ptr).process_depth(),
        major: krnl.prc_mp.spec_index(prc_ptr).view().current_lock_major(), minor: seq![prc_ptr] })) by { process_objects_wf_at(krnl.prc_mp, prc_ptr); };
    let process_res = krnl.wlock_process_unless_killed(prc_ptr, Ghost(cpu_id), Tracked(&mut *lctx));
    if process_res.is_none() {
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
        }
        return (Err(RetValueType::ErrorProcessKilled), Ghost(mid));
    }
    let Tracked(process_perm) = process_res.unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_container(ctn_ptr, Tracked(&mut *lctx), Tracked(container_perm));
        krnl.wunlock_process(prc_ptr, Tracked(&mut *lctx), Tracked(process_perm));
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
        proof {
            assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
            assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
            steps.end_kernel_step_container_released(&*krnl, &*lctx, cpu_id, ctn_ptr);
        }
        return (Err(RetValueType::ErrorThreadKilled), Ghost(mid));
    }
    let Tracked(thread_perm) = thread_res.unwrap();
    proof {
        assert(krnl.cpu_hw_cr3_pcid[cpu_id as int].view() == (krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_cr3, krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_pcid)) by {
            cpu_hw_cr3_pcid_needflush_wf_at(krnl.cpu_hw_cr3_pcid, krnl.cpu_arr, krnl.pcid_needflush, krnl.cpu_op.view().view(), cpu_id); reveal(LockedArray2D::typed_lock_map_aligned);
        };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&mid, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&mid, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
    }
    (Ok(Unmap4kLocked {
        ctn_ptr, prc_ptr, thrd_ptr, cpu_lock_perm: Tracked(cpu_perm), ctn_lock_perm: Tracked(container_perm), prc_lock_perm: Tracked(process_perm),
        thrd_lock_perm: Tracked(thread_perm),
    }), Ghost(mid))
}

/// Write-locks cpu `cpu_id` and its running thread for `syscall_unmap_4k`, rejecting an idle or killed cpu and a killed thread
/// with every lock released, no step, and the reason stated on the entry state; otherwise returns both locks held.
pub fn unmap_4k_lock_current_thread(krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId)
    -> (ret: Result<Unmap4kThreadLocked, RetValueType>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        cpu_id == old(lctx).cpu_id(),
        old(krnl).inv(),
        old(krnl).cpu_op.view().view()[cpu_id as int] is Trap,
        old(lctx).lock_phase() is Acquire,
        old(lctx).no_locks_held(),
        old(krnl).all_objects_unlocked(old(lctx)),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(steps).snapshot_k() == *old(krnl),
    ensures
        final(krnl).inv(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).thread_id() == old(lctx).thread_id(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        ret is Err ==> ({
            let r = ret->Err_0;
            let cpu = old(krnl).cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = old(krnl).thrd_mp.spec_index(thrd_ptr);
            &&& r is CpuIdle || r is ErrorThreadKilled
            &&& r is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(r is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_thrd is Some
            &&& !(r is CpuIdle) ==> old(krnl).thrd_mp.dom().contains(thrd_ptr) && old(krnl).prc_mp.dom().contains(thread.view().owning_prc)
            &&& r is ErrorThreadKilled ==> thread.being_killed()
            &&& !(r is CpuIdle) ==> final(krnl).cpu_arr.spec_index(cpu_id).view().view().view().state is Running
            &&& kernel_k_to_kernel_u(*final(krnl)) == kernel_k_to_kernel_u(*old(krnl))
            &&& final(lctx).lock_phase() is Release
            &&& final(lctx).no_locks_held()
            &&& final(krnl).all_objects_unlocked(final(lctx))
            &&& final(steps).snapshot_k() == *final(krnl)
            &&& final(steps).view() == old(steps).view()
        }),
        ret is Ok ==> ({
            let e = ret->Ok_0;
            let old_cpu = old(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu_lock = final(krnl).cpu_arr.spec_index(cpu_id).view();
            let cpu = cpu_lock.view().view();
            let thread = final(krnl).thrd_mp.spec_index(e.thrd_ptr).view();
            &&& *final(steps) == *old(steps)
            &&& final(lctx).lock_phase() is Acquire
            &&& final(lctx).cpu_lock_map().dom() =~= set![cpu_id]
            &&& final(lctx).container_lock_map().dom().is_empty()
            &&& final(lctx).process_lock_map().dom().is_empty()
            &&& final(lctx).thread_lock_map().dom() =~= set![e.thrd_ptr]
            &&& final(lctx).page_lock_map().dom().is_empty()
            &&& final(lctx).endpoint_lock_map().dom().is_empty()
            &&& final(lctx).scheduler_lock_map().dom().is_empty()
            &&& final(lctx).pcid_allocator_lock_map().dom().is_empty()
            &&& final(lctx).pcid_counter_lock_map().dom().is_empty()
            &&& final(lctx).cpu_set_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_lock_map().dom().is_empty()
            &&& final(lctx).iommu_table_lock_map().dom().is_empty()
            &&& final(lctx).iommu_root_table_lock_map().dom().is_empty()
            &&& final(lctx).pagetable_window_lock_map().dom().is_empty()
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ4k)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ2m)
            &&& final(lctx).holds_no_allocator_locks(PageSize::SZ1g)
            &&& final(lctx).pcid_needflush_lock_map().dom().is_empty()
            &&& final(lctx).cpu_offline_flag_lock_map().dom().is_empty()
            &&& typed_lock_map_contains_mode(final(lctx).cpu_lock_map(), cpu_id, TypedLockMode::Write)
            &&& typed_lock_map_contains_mode(final(lctx).thread_lock_map(), e.thrd_ptr, TypedLockMode::Write)
            &&& !old_cpu.locked()
            &&& cpu_lock.locking_thread() == (RwLockState::Write { thrd_id: final(lctx).thread_id(), lock_id: e.cpu_lock_perm.view().token() })
            &&& cpu == old_cpu.view().view() && cpu_lock.view().kernel_call_perm() is None
            &&& cpu_lock.being_killed() == old_cpu.being_killed() && cpu_lock.killer_info() == old_cpu.killer_info()
            &&& e.cpu_lock_perm.view().state() is WriteLock && e.cpu_lock_perm.view().thread_id() == final(lctx).thread_id()
            &&& wlock_ensures(old(krnl).thrd_mp.spec_index(e.thrd_ptr), final(krnl).thrd_mp.spec_index(e.thrd_ptr), old(krnl).thrd_mp.lock_id_by_key(e.thrd_ptr), final(lctx), e.thrd_lock_perm.view())
            &&& cpu.state is Running && !cpu_lock.being_killed()
            &&& cpu.current_prc == Some(e.prc_ptr) && cpu.current_thrd == Some(e.thrd_ptr)
            &&& final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == (cpu.current_cr3, cpu.current_pcid)
            &&& final(krnl).prc_mp.dom().contains(e.prc_ptr) && !final(krnl).prc_mp.spec_index(e.prc_ptr).view().zombie
            &&& final(krnl).ctn_mp.dom().contains(thread.owning_ctn)
            &&& final(krnl).thrd_mp.dom().contains(e.thrd_ptr) && !final(krnl).thrd_mp.spec_index(e.thrd_ptr).being_killed()
            &&& thread.state == (ThreadState::RUNNING { cpu_id }) && thread.owning_prc == e.prc_ptr
            &&& thread.syscall_progress.view() is None && thread.free_quota_pending_empty() && thread.temp_alloc_empty()
            &&& thread.reserved_pcid.view() is None
            &&& !final(krnl).thrd_mp.spec_index(e.thrd_ptr).view().exited.view()
            &&& *final(krnl) == (KernelK { cpu_arr: final(krnl).cpu_arr, cpu_op: final(krnl).cpu_op, thrd_mp: final(krnl).thrd_mp, ..*old(krnl) })
            &&& final(krnl).cpu_op.view().view() == old(krnl).cpu_op.view().view().update(cpu_id as int, CpuOpState::InStep)
            &&& final(krnl).cpu_arr.entries_unchanged_except(&old(krnl).cpu_arr, cpu_id)
            &&& final(krnl).thrd_mp.unchanged_except(&old(krnl).thrd_mp, e.thrd_ptr)
        }),
{
    proof { kernel_snapshot_k_equal_implies_nonlock_fields_unchanged(&*steps, &*krnl); }
    let cpu_lock_res = wlock_cpu_if_running(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id);
    if cpu_lock_res.is_none() {
        return Err(RetValueType::CpuIdle);
    }
    let Tracked(cpu_perm) = cpu_lock_res.unwrap();
    assert({
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view();
        &&& cpu.current_process() is Some
        &&& cpu.current_thread() is Some
        &&& krnl.ctn_mp.dom().contains(cpu.owning_container())
        &&& krnl.prc_mp.dom().contains(cpu.current_process().unwrap())
        &&& !krnl.prc_mp.spec_index(cpu.current_process().unwrap()).view().zombie
        &&& krnl.thrd_mp.dom().contains(cpu.current_thread().unwrap())
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().owning_prc == cpu.current_process().unwrap()
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().owning_ctn == cpu.owning_container()
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().state == (ThreadState::RUNNING { cpu_id })
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().ctn_depth == cpu.view().ctn_depth
        &&& krnl.thrd_mp.spec_index(cpu.current_thread().unwrap()).view().prc_depth == cpu.view().prc_depth
    }) by {
        let cpu = krnl.cpu_arr.spec_index(cpu_id).view().view().view();
        container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); process_cpu_wf_at(krnl.prc_mp, krnl.cpu_arr, cpu_id);
        process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, cpu.current_thrd.unwrap());
        process_thread_wf_ctn_depth_at(krnl.ctn_mp, krnl.prc_mp, krnl.thrd_mp, krnl.thrd_mp.spec_index(cpu.current_thrd.unwrap()).view().owning_prc, cpu.current_thrd.unwrap()); container_process_wf_process_at(krnl.ctn_mp, krnl.prc_mp, cpu.current_prc.unwrap());
    };
    let cpu = krnl.cpu_arr.borrow_typed(cpu_id, Ghost(lctx.cpu_lock_map()), Tracked(&*lctx), Tracked(&cpu_perm));
    let prc_ptr = cpu.current_process().unwrap();
    let thrd_ptr = cpu.current_thread().unwrap();
    let thread_res = krnl.wlock_current_running_thread_unless_killed(thrd_ptr, Tracked(&mut *lctx));
    if thread_res.is_none() {
        krnl.wunlock_own_cpu(cpu_id, Tracked(&mut *lctx), Tracked(cpu_perm));
        proof {
            steps.end_kernel_step_restored_locks(&*krnl, &*lctx, cpu_id, None, None, Some(thrd_ptr), None, None, None);
        }
        return Err(RetValueType::ErrorThreadKilled);
    }
    let Tracked(thread_perm) = thread_res.unwrap();
    Ok(Unmap4kThreadLocked { prc_ptr, thrd_ptr, cpu_lock_perm: Tracked(cpu_perm), thrd_lock_perm: Tracked(thread_perm) })
}
} // verus!
