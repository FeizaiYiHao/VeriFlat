use vstd::prelude::*;
use crate::*;

verus! {
/// While the caller write-holds its cpu and thread, write-holds the thread's process unless the thread is not dangling, its
/// thread changes only pending 4K quota, and its held cpus and processes keep their `entry` objects, `krnl` projects the
/// caller's held objects and the thread's process as each refund step requires.
pub proof fn refund_unmap_4k_step_pre_from_k(krnl: &KernelK, entry: &KernelK, lctx: &LocalContext, held: &LocalContext, thrd_ptr: RwLockThreadPtr)
    requires
        krnl.inv(),
        entry.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        typed_lock_maps_aligned(entry, held),
        typed_lock_maps_unchanged(held, lctx),
        lctx.cpu_id() == held.cpu_id(),
        index_valid(NUM_CPUS, held.cpu_id()),
        typed_lock_map_contains_mode(held.cpu_lock_map(), held.cpu_id(), TypedLockMode::Write),
        typed_lock_map_contains_mode(held.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(held.process_lock_map(), entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc, TypedLockMode::Write) || !thread_is_dangling(entry.thrd_mp.spec_index(thrd_ptr)),
        entry.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
            indirect_free_quota_pending_4k: krnl.thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..entry.thrd_mp.spec_index(thrd_ptr).view() }),
        held_processes_unchanged(entry.prc_mp, krnl.prc_mp, held),
        held_cpus_unchanged(entry.cpu_arr, krnl.cpu_arr, held),
        krnl.cpu_op.view().view()[held.cpu_id() as int] == entry.cpu_op.view().view()[held.cpu_id() as int],
    ensures
        ({
            let u = kernel_k_to_kernel_u(*krnl);
            let entry_u = kernel_k_to_kernel_u(*entry);
            let thread = entry.thrd_mp.spec_index(thrd_ptr).view();
            &&& u.cpu_arr[held.cpu_id() as int].lock_state == (LockStateU::WriteLocked { writer: held.cpu_id() })
            &&& u.cpu_arr[held.cpu_id() as int].current_thrd == entry.cpu_arr.spec_index(held.cpu_id()).view().view().view().current_thrd
            &&& u.thrd_mp.dom().contains(thrd_ptr)
            &&& u.thrd_mp[thrd_ptr].lock_state is WriteLocked
            &&& u.thrd_mp[thrd_ptr].owning_ctn == thread.owning_ctn
            &&& u.thrd_mp[thrd_ptr].owning_prc == thread.owning_prc
            &&& u.thrd_mp[thrd_ptr].syscall_progress == thread.syscall_progress.view()
            &&& u.thrd_mp[thrd_ptr].quota_4k == thread.quota_4k
            &&& u.prc_mp.dom().contains(thread.owning_prc)
            &&& typed_lock_map_contains_mode(held.process_lock_map(), thread.owning_prc, TypedLockMode::Write) ==> u.prc_mp[thread.owning_prc].lock_state is WriteLocked
            &&& !entry.prc_mp.spec_index(thread.owning_prc).view().zombie && typed_lock_map_contains_mode(held.pagetable_lock_map(), entry.prc_mp.spec_index(thread.owning_prc).view().pt_ptr, TypedLockMode::Write) ==> {
                &&& u.prc_mp[thread.owning_prc].pt is Some
                &&& u.prc_mp[thread.owning_prc].pt->Some_0.lock_state is WriteLocked
            }
            &&& !entry.prc_mp.spec_index(thread.owning_prc).view().zombie && typed_lock_map_contains_mode(held.pagetable_lock_map(), entry.prc_mp.spec_index(thread.owning_prc).view().pt_ptr, TypedLockMode::Read) ==> {
                &&& u.prc_mp[thread.owning_prc].pt is Some
                &&& u.prc_mp[thread.owning_prc].pt->Some_0.lock_state is ReadLocked
            }
            &&& u.ctn_mp.dom().contains(thread.owning_ctn)
            &&& typed_lock_map_contains_mode(held.container_lock_map(), thread.owning_ctn, TypedLockMode::Write) ==> {
                &&& u.ctn_mp.dom().contains(thread.owning_ctn)
                &&& u.ctn_mp[thread.owning_ctn].lock_state is WriteLocked
            }
            &&& u.cpu_arr[held.cpu_id() as int] == entry_u.cpu_arr[held.cpu_id() as int]
            &&& forall|p: RwLockProcessPtr| #![trigger held.process_lock_map().dom().contains(p)] held.process_lock_map().dom().contains(p) ==> {
                &&& u.prc_mp.dom().contains(p)
                &&& u.prc_mp[p].lock_state == entry_u.prc_mp[p].lock_state
                &&& u.prc_mp[p].being_killed == entry_u.prc_mp[p].being_killed
                &&& u.prc_mp[p].owning_ctn == entry_u.prc_mp[p].owning_ctn
                &&& u.prc_mp[p].depth == entry_u.prc_mp[p].depth
            }
        }),
{
    if !typed_lock_map_contains_mode(held.process_lock_map(), entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc, TypedLockMode::Write) {
        process_thread_wf_thread_at(entry.prc_mp, entry.thrd_mp, thrd_ptr); process_thread_wf_thread_at(krnl.prc_mp, krnl.thrd_mp, thrd_ptr);
    }
    write_held_context_implies_projected_context_write_locked(krnl, lctx, held.cpu_id(), entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc, thrd_ptr, None);
    container_thread_wf_thread_at(krnl.ctn_mp, krnl.thrd_mp, thrd_ptr); kernel_container_projection_at(krnl, krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn);
    kernel_cpu_projection_at(krnl, held.cpu_id()); kernel_cpu_projection_at(entry, held.cpu_id()); kernel_thread_projection_at(krnl, thrd_ptr);
    entry.prc_mp.typed_lock_map_aligned_held_in_dom(held.process_lock_map(), held.thread_id()); broadcast use kernel_process_lock_state_projection_at;
    let owner_table = entry.prc_mp.spec_index(entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc).view().pt_ptr;
    if typed_lock_map_contains_mode(lctx.pagetable_lock_map(), owner_table, TypedLockMode::Read) {
        krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), owner_table); kernel_process_projection_at(krnl, entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc);
    }
}

/// The refund steps `steps[start + k]` taken from the refund snapshots `refunds[k]`, each of which keeps what
/// `refund_unmap_4k_step_pre_from_k` asks of `entry` and `held`, project the caller's held objects and the thread's process
/// as each refund step requires, for the first `count` of them.
pub proof fn refund_unmap_4k_steps_from_k(steps: Seq<KernelStep>, start: int, refunds: Seq<KernelK>, posts: Seq<KernelK>, entry: &KernelK, held: &LocalContext, thrd_ptr: RwLockThreadPtr, count: int)
    requires
        0 <= start,
        0 <= count <= refunds.len(),
        posts.len() == refunds.len(),
        start + refunds.len() <= steps.len(),
        entry.inv(),
        typed_lock_maps_aligned(entry, held),
        index_valid(NUM_CPUS, held.cpu_id()),
        typed_lock_map_contains_mode(held.cpu_lock_map(), held.cpu_id(), TypedLockMode::Write),
        typed_lock_map_contains_mode(held.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(held.process_lock_map(), entry.thrd_mp.spec_index(thrd_ptr).view().owning_prc, TypedLockMode::Write) || !thread_is_dangling(entry.thrd_mp.spec_index(thrd_ptr)),
        entry.thrd_mp.dom().contains(thrd_ptr),
        forall|k: int| #![trigger refunds[k]] 0 <= k < refunds.len() ==> {
            let thread = entry.thrd_mp.spec_index(thrd_ptr).view();
            let q_pre = refunds[k].allc_4k_mp.spec_index(refunds[k].ctn_mp.spec_index(thread.owning_ctn).view_rodata().view().allc_ptr_4k).quota.view().view();
            let q_post = posts[k].allc_4k_mp.spec_index(posts[k].ctn_mp.spec_index(thread.owning_ctn).view_rodata().view().allc_ptr_4k).quota.view().view();
            &&& steps[start + k].old_u == kernel_k_to_kernel_u(refunds[k])
            &&& kernel_u_container_quota_4k_increased(steps[start + k].old_u, steps[start + k].new_u, thread.owning_ctn)
            &&& steps[start + k].new_u == kernel_k_to_kernel_u(posts[k])
            &&& posts[k] == (KernelK { cpu_op: posts[k].cpu_op, thrd_mp: posts[k].thrd_mp, allc_4k_mp: posts[k].allc_4k_mp, ..refunds[k] })
            &&& q_post != q_pre ==> 0 < thread.direct_free_quota_pending_4k.view() && q_post == q_pre + thread.direct_free_quota_pending_4k.view()
            &&& refunds[k].inv()
            &&& typed_lock_maps_aligned(&refunds[k], held)
            &&& refunds[k].thrd_mp.dom().contains(thrd_ptr)
            &&& refunds[k].thrd_mp.spec_index(thrd_ptr).view() == (Thread { direct_free_quota_pending_4k: refunds[k].thrd_mp.spec_index(thrd_ptr).view().direct_free_quota_pending_4k,
                indirect_free_quota_pending_4k: refunds[k].thrd_mp.spec_index(thrd_ptr).view().indirect_free_quota_pending_4k, ..entry.thrd_mp.spec_index(thrd_ptr).view() })
            &&& held_processes_unchanged(entry.prc_mp, refunds[k].prc_mp, held)
            &&& held_cpus_unchanged(entry.cpu_arr, refunds[k].cpu_arr, held)
            &&& refunds[k].cpu_op.view().view()[held.cpu_id() as int] == entry.cpu_op.view().view()[held.cpu_id() as int]
        },
    ensures
        forall|j: int| #![trigger steps[j]] start <= j < start + count ==> {
            let old_u = steps[j].old_u;
            let thread = entry.thrd_mp.spec_index(thrd_ptr).view();
            &&& kernel_u_container_quota_4k_increased(old_u, steps[j].new_u, thread.owning_ctn)
            &&& old_u.cpu_arr[held.cpu_id() as int].lock_state == (LockStateU::WriteLocked { writer: held.cpu_id() })
            &&& old_u.cpu_arr[held.cpu_id() as int].current_thrd == entry.cpu_arr.spec_index(held.cpu_id()).view().view().view().current_thrd
            &&& old_u.thrd_mp.dom().contains(thrd_ptr)
            &&& old_u.thrd_mp[thrd_ptr].lock_state is WriteLocked
            &&& old_u.thrd_mp[thrd_ptr].owning_ctn == thread.owning_ctn
            &&& old_u.thrd_mp[thrd_ptr].owning_prc == thread.owning_prc
            &&& old_u.thrd_mp[thrd_ptr].syscall_progress == thread.syscall_progress.view()
            &&& old_u.thrd_mp[thrd_ptr].quota_4k == thread.quota_4k
            &&& thread.direct_free_quota_pending_4k.view() == 0 ==> steps[j].new_u.ctn_mp[thread.owning_ctn] == old_u.ctn_mp[thread.owning_ctn]
            &&& steps[j].new_u.ctn_mp[thread.owning_ctn] != old_u.ctn_mp[thread.owning_ctn]
                ==> 0 < thread.direct_free_quota_pending_4k.view() && steps[j].new_u.ctn_mp[thread.owning_ctn].quota_4k == old_u.ctn_mp[thread.owning_ctn].quota_4k + thread.direct_free_quota_pending_4k.view()
            &&& old_u.prc_mp.dom().contains(thread.owning_prc)
            &&& typed_lock_map_contains_mode(held.process_lock_map(), thread.owning_prc, TypedLockMode::Write) ==> old_u.prc_mp[thread.owning_prc].lock_state is WriteLocked
            &&& !entry.prc_mp.spec_index(thread.owning_prc).view().zombie && typed_lock_map_contains_mode(held.pagetable_lock_map(), entry.prc_mp.spec_index(thread.owning_prc).view().pt_ptr, TypedLockMode::Write) ==> {
                &&& old_u.prc_mp[thread.owning_prc].pt is Some
                &&& old_u.prc_mp[thread.owning_prc].pt->Some_0.lock_state is WriteLocked
            }
            &&& !entry.prc_mp.spec_index(thread.owning_prc).view().zombie && typed_lock_map_contains_mode(held.pagetable_lock_map(), entry.prc_mp.spec_index(thread.owning_prc).view().pt_ptr, TypedLockMode::Read) ==> {
                &&& old_u.prc_mp[thread.owning_prc].pt is Some
                &&& old_u.prc_mp[thread.owning_prc].pt->Some_0.lock_state is ReadLocked
            }
            &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
            &&& typed_lock_map_contains_mode(held.container_lock_map(), thread.owning_ctn, TypedLockMode::Write) ==> {
                &&& old_u.ctn_mp.dom().contains(thread.owning_ctn)
                &&& old_u.ctn_mp[thread.owning_ctn].lock_state is WriteLocked
            }
            &&& old_u.cpu_arr[held.cpu_id() as int] == kernel_k_to_kernel_u(*entry).cpu_arr[held.cpu_id() as int]
            &&& forall|p: RwLockProcessPtr| #![trigger held.process_lock_map().dom().contains(p)] held.process_lock_map().dom().contains(p) ==> {
                &&& old_u.prc_mp.dom().contains(p)
                &&& old_u.prc_mp[p].lock_state == kernel_k_to_kernel_u(*entry).prc_mp[p].lock_state
                &&& old_u.prc_mp[p].being_killed == kernel_k_to_kernel_u(*entry).prc_mp[p].being_killed
                &&& old_u.prc_mp[p].owning_ctn == kernel_k_to_kernel_u(*entry).prc_mp[p].owning_ctn
                &&& old_u.prc_mp[p].depth == kernel_k_to_kernel_u(*entry).prc_mp[p].depth
            }
        },
    decreases count,
{
    if count > 0 {
        refund_unmap_4k_steps_from_k(steps, start, refunds, posts, entry, held, thrd_ptr, count - 1);
        refund_unmap_4k_step_pre_from_k(&refunds[count - 1], entry, held, held, thrd_ptr);
        let own = entry.thrd_mp.spec_index(thrd_ptr).view().owning_ctn;
        kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&refunds[count - 1]);
        kernel_k_to_kernel_u_implies_domains_and_scalars_from_k(&posts[count - 1]);
        kernel_container_projection_at(&refunds[count - 1], own); kernel_container_projection_at(&posts[count - 1], own);
    }
}
} // verus!
