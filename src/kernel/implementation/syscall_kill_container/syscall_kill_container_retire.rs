use vstd::prelude::*;
use crate::*;
use super::super::syscall_kill_process::syscall_kill_process_spec::*;
use super::syscall_kill_container_retire_lock::*;
use super::syscall_kill_container_retire_record::kill_container_retire_commit_and_record;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_spec::{kill_container_progress, kill_container_table_count, kill_container_page_move_count, kill_container_own_count, kill_container_other_count, kill_container_ctn_retire_count};
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_pages_spec::kill_container_pages_killer_state;
#[cfg(verus_keep_ghost)]
use super::syscall_kill_container_retire_eof_entry::kill_container_retire_eof_object_pages;

verus! {
/// Retire the empty marked child `ctn_ptr` of `parent_ptr` into `owner_ptr`: lock what it holds and `owner_ptr`'s pools and quotas, remove it, give its pages to `owner_ptr`, release its locks and cpu set `cpu_set_ptr`, and walk the parent again.
pub(crate) fn kill_container_retire(
    krnl: &mut KernelK, Tracked(lctx): Tracked<&mut LocalContext>, Tracked(steps): Tracked<&mut KernelSteps>, cpu_id: CpuId, prc_ptr: RwLockProcessPtr,
    thrd_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr, parent_ptr: RwLockContainerPtr, owner_ptr: RwLockContainerPtr, cpu_set_ptr: RwLockCpuSetPtr,
    Tracked(cpu_perm): Tracked<&LockPerm>, Tracked(process_perm): Tracked<&LockPerm>, Tracked(thread_perm): Tracked<&LockPerm>, Tracked(container_perm): Tracked<LockPerm>,
    Tracked(parent_perm): Tracked<&LockPerm>, Tracked(owner_perm): Tracked<&LockPerm>, Tracked(cpu_set_perm): Tracked<LockPerm>,
    Ghost(start): Ghost<int>, Ghost(pre): Ghost<KernelU>, Ghost(ctx): Ghost<KillTraceCtx>,
)
    requires
        old(krnl).inv(),
        typed_lock_maps_aligned(old(krnl), old(lctx)),
        old(lctx).kernel_view_locking_state() is Acquire,
        old(steps).snapshot_k() == *old(krnl),
        0 <= start <= old(steps).view().len(),
        kill_partial_trace(old(steps).view().subrange(start, old(steps).view().len() as int), pre, cpu_id, ctx),
        ctx is Container,
        kill_container_pages_killer_state(*old(krnl), *old(lctx), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, owner_ptr, *cpu_perm, *process_perm, *thread_perm, container_perm,
            *owner_perm),
        old(lctx).holds_no_allocator_locks(PageSize::SZ4k),
        old(lctx).holds_no_allocator_locks(PageSize::SZ2m),
        old(lctx).holds_no_allocator_locks(PageSize::SZ1g),
        old(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(ctn_ptr, ContainerKillStage::Retire),
        !old(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        old(krnl).ctn_mp.spec_index(owner_ptr).view_rodata().view().depth < old(krnl).ctn_mp.spec_index(ctn_ptr).view_rodata().view().depth,
        typed_lock_map_contains_mode(old(lctx).container_lock_map(), parent_ptr, TypedLockMode::Write),
        parent_perm.state() is WriteLock && parent_perm.thread_id() == old(lctx).thread_id(),
        parent_perm.lock_id() == old(krnl).ctn_mp.spec_index(parent_ptr).locking_thread()->Write_lock_id,
        old(lctx).cpu_set_lock_map().dom() =~= set![cpu_set_ptr],
        typed_lock_map_contains_mode(old(lctx).cpu_set_lock_map(), cpu_set_ptr, TypedLockMode::Write),
        cpu_set_perm.state() is WriteLock && cpu_set_perm.thread_id() == old(lctx).thread_id(),
        cpu_set_perm.lock_id() == old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).locking_thread()->Write_lock_id,
        ({
            let target = old(krnl).ctn_mp.spec_index(ctn_ptr);
            let ro = target.view_rodata().view();
            &&& ro.cpu_set == cpu_set_ptr
            &&& ro.parent == Some(parent_ptr)
            &&& target.view().uppertree_seq.view().contains(owner_ptr)
            &&& target.view().retire_ready.view()
            &&& old(krnl).cpu_set_mp.spec_index(cpu_set_ptr).view().owned_cpus.view().is_empty()
        }),
        old(krnl).cpu_arr.spec_index(cpu_id).view().view().kernel_call_perm() is None,
    ensures
        final(krnl).inv(),
        typed_lock_maps_aligned(final(krnl), final(lctx)),
        final(lctx).thread_id() == old(lctx).thread_id(),
        final(lctx).cpu_id() == old(lctx).cpu_id(),
        final(lctx).kernel_view_locking_state() is Acquire,
        final(steps).snapshot_k() == *final(krnl),
        old(steps).view().len() <= final(steps).view().len(),
        forall|base: Seq<KernelStep>| kernel_steps_prefix_unchanged(base, old(steps).view()) ==> #[trigger] kernel_steps_prefix_unchanged(base, final(steps).view()),
        kill_partial_trace(final(steps).view().subrange(start, final(steps).view().len() as int), pre, cpu_id, ctx),
        kill_container_table_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_table_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_other_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_other_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_own_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) <= kill_container_own_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1,
        kill_container_page_move_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id) == kill_container_page_move_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id),
        kill_container_ctn_retire_count(old(steps).view().subrange(start, old(steps).view().len() as int), cpu_id) + 1 <= kill_container_ctn_retire_count(final(steps).view().subrange(start, final(steps).view().len() as int), cpu_id),
        killer_held_context(*final(krnl), *final(lctx), prc_ptr, thrd_ptr, final(lctx).container_lock_map().dom()),
        final(lctx).thread_lock_map().dom() =~= set![thrd_ptr],
        final(lctx).process_lock_map().dom() =~= set![prc_ptr],
        final(lctx).container_lock_map() == old(lctx).container_lock_map().remove(ctn_ptr),
        final(lctx).cpu_set_lock_map().dom().is_empty(),
        final(lctx).cpu_offline_flag_lock_map().dom().is_empty(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == kill_container_progress(parent_ptr, ContainerKillStage::Walk),
        !final(krnl).thrd_mp.spec_index(thrd_ptr).view().exited.view(),
        forall|c: RwLockContainerPtr| #![trigger old(lctx).container_lock_map().dom().contains(c)] old(lctx).container_lock_map().dom().contains(c) && c != ctn_ptr ==> {
            let old_c = old(krnl).ctn_mp.spec_index(c);
            let new_c = final(krnl).ctn_mp.spec_index(c);
            &&& final(krnl).ctn_mp.dom().contains(c)
            &&& new_c.locking_thread() == old_c.locking_thread()
            &&& new_c.killer_info() == old_c.killer_info()
            &&& new_c.view_rodata() == old_c.view_rodata()
            &&& new_c.view().uppertree_seq == old_c.view().uppertree_seq
            &&& typed_lock_map_contains_mode(old(lctx).container_lock_map(), c, TypedLockMode::Write) ==> new_c.view().root_process_removed.view() == old_c.view().root_process_removed.view()
            &&& new_c.view().retire_ready.view() == old_c.view().retire_ready.view()
            &&& c == parent_ptr ==> new_c.view().children.view() == old_c.view().children.view().remove_value(ctn_ptr)
            &&& c != parent_ptr ==> new_c.view().children.view() == old_c.view().children.view()
        },
        forall|c: RwLockContainerPtr| #![trigger final(krnl).ctn_mp.spec_index(c)] old(lctx).container_lock_map().dom().contains(c) && c != ctn_ptr
            ==> final(krnl).ctn_mp.dom().contains(c) && final(krnl).ctn_mp.spec_index(c).locking_thread() == old(krnl).ctn_mp.spec_index(c).locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().view() == old(krnl).cpu_arr.spec_index(cpu_id).view().view(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread() == old(krnl).cpu_arr.spec_index(cpu_id).view().locking_thread(),
        final(krnl).cpu_arr.spec_index(cpu_id).view().control() == old(krnl).cpu_arr.spec_index(cpu_id).view().control(),
        final(krnl).cpu_hw_cr3_pcid[cpu_id as int].view() == old(krnl).cpu_hw_cr3_pcid[cpu_id as int].view(),
        ({
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view() == old(krnl).prc_mp.spec_index(prc_ptr).view()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).view_rodata() == old(krnl).prc_mp.spec_index(prc_ptr).view_rodata()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).locking_thread() == old(krnl).prc_mp.spec_index(prc_ptr).locking_thread()
            &&& final(krnl).prc_mp.spec_index(prc_ptr).control() == old(krnl).prc_mp.spec_index(prc_ptr).control()
        }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).view() == (Thread { syscall_progress: final(krnl).thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..old(krnl).thrd_mp.spec_index(thrd_ptr).view() }),
        final(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread() == old(krnl).thrd_mp.spec_index(thrd_ptr).locking_thread(),
        final(krnl).thrd_mp.spec_index(thrd_ptr).being_killed() == old(krnl).thrd_mp.spec_index(thrd_ptr).being_killed(),
{
    let ghost entry = *krnl;
    proof {
        thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id); container_cpu_wf_cpu_at(krnl.ctn_mp, krnl.cpu_set_mp, krnl.cpu_arr, cpu_id);
        container_kill_retire_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
        kill_container_retire_eof_object_pages(*krnl, ctn_ptr, parent_ptr, owner_ptr);
        container_allocator_wf_at(krnl.ctn_mp, krnl.allc_4k_mp, krnl.allc_2m_mp, krnl.allc_1g_mp, ctn_ptr);
    }
    let tracked mut flag_perms: Map<CpuId, LockPerm> = Map::tracked_empty();
    let Tracked(pcid_perm) = kill_container_retire_lock_flags_pcid(krnl, Tracked(&mut *lctx), thrd_ptr, ctn_ptr, Tracked(&mut flag_perms));
    let ghost flags_k = *krnl;
    let Tracked(page_perms) = kill_container_retire_lock_object_pages(krnl, Tracked(&mut *lctx), thrd_ptr, ctn_ptr);
    let tracked mut shard_perms: Map<CpuId, LockPerm> = Map::tracked_empty();
    kill_container_retire_lock_shards(krnl, Tracked(&mut *lctx), thrd_ptr, ctn_ptr, Tracked(&mut shard_perms));
    let tracked mut caches_4k: Map<CpuId, LockPerm> = Map::tracked_empty();
    let tracked mut caches_2m: Map<CpuId, LockPerm> = Map::tracked_empty();
    let tracked mut caches_1g: Map<CpuId, LockPerm> = Map::tracked_empty();
    kill_container_retire_lock_caches(krnl, Tracked(&mut *lctx), thrd_ptr, ctn_ptr, Tracked(&mut caches_4k), Tracked(&mut caches_2m), Tracked(&mut caches_1g));
    let tracked mut pools_4k: Map<RwLockPageAllocatorPtr, LockPerm> = Map::tracked_empty();
    let tracked mut pools_2m: Map<RwLockPageAllocatorPtr, LockPerm> = Map::tracked_empty();
    let tracked mut quotas_4k: Map<RwLockPageAllocatorPtr, LockPerm> = Map::tracked_empty();
    let tracked mut quotas_2m: Map<RwLockPageAllocatorPtr, LockPerm> = Map::tracked_empty();
    let (Tracked(pool_1g), Tracked(quota_1g)) = kill_container_retire_lock_pools_quotas(krnl, Tracked(&mut *lctx), thrd_ptr, ctn_ptr, owner_ptr, Tracked(&mut pools_4k),
        Tracked(&mut pools_2m), Tracked(&mut quotas_4k), Tracked(&mut quotas_2m));
    proof {
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&entry, &*krnl)) by { broadcast use kernel_cpu_process_thread_nonlock_fields_unchanged_transitive; };
        assert(kernel_endpoint_nonlock_fields_unchanged(entry.ep_mp, krnl.ep_mp)) by { broadcast use group_kernel_endpoint_nonlock_fields_unchanged_transitive; };
        let mid = KernelK { pcid_allc_mp: entry.pcid_allc_mp, ..*krnl };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&flags_k, &*krnl)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&KernelK { pcid_allc_mp: entry.pcid_allc_mp, ..flags_k }, &mid)) by { reveal(kernel_container_nonlock_fields_and_quotas_unchanged); };
        assert(kernel_container_nonlock_fields_and_quotas_unchanged(&entry, &mid)) by { broadcast use kernel_container_nonlock_fields_and_quotas_unchanged_transitive; };
        assert(kernel_cpu_process_thread_nonlock_fields_unchanged(&entry, &mid)) by { reveal(kernel_cpu_process_thread_nonlock_fields_unchanged); };
    }
    kill_container_retire_commit_and_record(krnl, Tracked(&mut *lctx), Tracked(&mut *steps), cpu_id, prc_ptr, thrd_ptr, ctn_ptr, parent_ptr, owner_ptr, cpu_set_ptr,
        Tracked(thread_perm), Tracked(container_perm), Tracked(parent_perm), Tracked(owner_perm), Tracked(cpu_set_perm), Tracked(flag_perms), Tracked(pcid_perm), Tracked(shard_perms),
        Tracked(caches_4k), Tracked(caches_2m), Tracked(caches_1g), Tracked(pools_4k), Tracked(pools_2m), Tracked(pool_1g), Tracked(quotas_4k), Tracked(quotas_2m), Tracked(quota_1g),
        Tracked(page_perms), Ghost(start), Ghost(pre), Ghost(ctx));
}
} // verus!
