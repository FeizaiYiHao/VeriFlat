//! Round 5: the closed world of every syscall covered so far, and its two properties for a cpu inside a syscall: it is
//! never blocked (`world_inv_implies_never_blocked`), and it leaves within the per-call bound of its own steps
//! (`world_quiescent_conformant_fair_implies_leaves_within_call_bound`). Adding a syscall family means one file with its labels,
//! inside predicate, frame lemmas, call traces, and bound, plus one line in each dispatch below. The 1G, PCI BAR, 2M,
//! IOMMU, and `unmap_caller_4k` families joined in the integration round of 2026-11-30, `new_container` in round 25 (in
//! `in_world` since round 28).
use vstd::prelude::*;
use crate::*;
use crate::kc_kernel::*;
use crate::trace::*;
use crate::pagetable_locks::*;
use crate::frame::*;
use crate::family_traced::*;
use crate::family_alloc::*;
use crate::family_new_thread::*;
use crate::family_cpu::*;
use crate::family_pci::*;
use crate::family_schedule::*;
use crate::family_env::*;
use crate::fill_quota::*;
use crate::family_split_merge::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::kill_own::*;
use crate::kill_enabled::*;
use crate::kill_container::*;
use crate::family_new_process::*;
use crate::family_new_container::*;
use crate::family_reply_dangling::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_reply_spec::ipc_reply_wake_take_over_step_pre;
use crate::family_exit::*;
use crate::exit_own::*;
use crate::family_offline::*;
use crate::family_ipc::*;
use crate::family_call_reply::*;
use crate::family_map_1g::*;
use crate::family_pci_bar::*;
use crate::family_map_2m::*;
use crate::family_iommu::*;
use crate::family_unmap_caller::*;
use crate::iommu_frame::*;
use crate::family_ipc_endpoint::*;
use crate::family_share_caller::*;
use crate::family_ipc_pages::*;
use crate::reclaim_enabled::*;
use crate::run_queue::*;
use crate::run_steps::*;
use veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_endpoint_exit_step_pre;
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;
use veriflat_syscall_new_thread::syscall_new_thread::syscall_new_thread_spec::*;

verus! {
/// The labels of the world, one family per line.
pub open spec fn world_label(l: StepLabel) -> bool {
    ||| traced_label(l) // the container lock and release steps, new_endpoint, alloc_quota_4k, mmap_4k, unmap_4k
    ||| alloc_label(l) // alloc_thread_quota_4k, alloc_quota_2m, alloc_thread_quota_2m, alloc_quota_1g, alloc_thread_quota_1g, return_quota_*, return_thread_quota_*
    ||| new_thread_label(l) // new_thread, new_thread_with_endpoint
    ||| cpu_label(l) // cpu_offline_request, cpu_online, cpu_offline_request_child, cpu_online_child
    ||| pci_label(l) // pci_attach_dma, pci_claim
    ||| schedule_label(l) // schedule, rebalance_pull, rebalance_orphan_pull
    ||| split_merge_label(l) // split_2m, merge_2m
    ||| env_label(l) // trap entry, return, and divert, register changes, TLB and context-cache fills
    ||| kill_label(l) // kill_process, its eight killed-thread reclaim steps included; kill_container's process steps
    ||| kc_label(l) // kill_container's own steps
    ||| new_process_label(l) // new_process, new_process_with_endpoint, new_process_with_iommu_and_endpoint
    ||| exit_label(l) // thread_exit (no killed-thread reclaim steps since round 36)
    ||| offline_label(l) // cpu_offline_check
    ||| ipc_label(l) // ordinary IPC: block and rendezvous, PCI payload included
    ||| call_reply_label(l) // call, page-fault entry, receive_call, reply_and_receive and reply to a live caller, set_pager (caller_pcid records no step)
    ||| map_1g_label(l) // mmap_1g, unmap_1g
    ||| pci_bar_label(l) // map_pci_bar_4k, map_pci_bar_2m, unmap_pci_bar_4k, unmap_pci_bar_2m
    ||| map_2m_label(l) // mmap_2m, unmap_2m
    ||| iommu_label(l) // iommu_map_4k, iommu_unmap_4k
    ||| unmap_caller_label(l) // unmap_caller_4k
    ||| ipc_endpoint_label(l) // send_endpoint, receive_endpoint meeting a waiting peer (not in `in_world`: conditional theorem)
    ||| share_caller_label(l) // share_caller_4k, whose share steps are the Share4k labels of `new_process_label` taken by a pager
    ||| ipc_pages_label(l) // send_pages, receive_pages meeting a waiting peer (not in `in_world`: conditional theorem); shares as above
    ||| new_container_label(l) // new_container, new_container_with_endpoint; shares as above
    ||| reply_dangling_label(l) // reply, reply_and_receive to a dangling caller (not in `in_world`: no step bound)
}

/// The liveness-side restrictions on world steps, clauses U lacks (`u_gaps.md`): `share_directory_room` (G26), which reads
/// the successor state too, and the start-state restriction `kc_allowed` (G36).
pub open spec fn world_post_allowed(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId) -> bool {
    share_directory_room(u, u2, l, d) && kc_allowed(u)
}


/// `s2` follows `s` by the world step `s` records, from a well-formed state: one with the ownership facts and the
/// container-kill facts, both proved of the projection of every well-formed kernel.
pub open spec fn world_step(s: Snap, s2: Snap) -> bool {
    kernel_u_ownership_wf(s.u) && kernel_u_kill_container_facts(s.u) && world_label(s.label) && world_post_allowed(s.u, s2.u, s.label, s.cpu)
        && labeled_step(s.label, s.u, s2.u, s.cpu)
}

/// Every step of `b` is a world step.
pub open spec fn world_behavior(b: Execution<Snap>) -> bool { forall|i: nat| #[trigger] world_step(b(i), b(i + 1)) }

/// `c` is inside a multi-step syscall of the world; the one-step families have no inside. A cpu between its container
/// lock step and its next step, or between the finish step of endpoint creation and the release step, holds its cpu and
/// nothing of its running thread: it is inside as `in_container_hold` and, like the offline check's window, as
/// `in_offline_check`.
pub open spec fn in_world(u: KernelU, c: CpuId) -> bool {
    ||| in_traced(u, c) || in_new_thread(u, c) || in_new_process(u, c) || in_offline_check(u, c)
    ||| in_map_1g(u, c) || in_pci_bar(u, c) || in_map_2m(u, c) || in_iommu(u, c) || in_unmap_caller(u, c) || in_share_caller(u, c)
    ||| in_new_container(u, c)
}

/// Some step of `c` inside a world syscall is enabled. For a cpu that holds its cpu and nothing of its running thread the
/// world invariant gives the offline check's release step when the cpu does not hold its container, and otherwise the
/// container release step (in `traced_next_pre`), whose recorded owner comes from `kernel_u_own_container_owner_wf`: the
/// world invariant does not carry `cpu_and_container_held`, which the pilot carries (`container_holder`).
pub open spec fn world_next_pre(u: KernelU, c: CpuId) -> bool {
    ||| traced_next_pre(u, c) || new_thread_exit_step_pre(u, c) || new_process_next_pre(u, c) || cpu_offline_check_release_step_pre(u, c)
    ||| map_1g_next_pre(u, c) || pci_bar_next_pre(u, c) || map_2m_next_pre(u, c) || iommu_next_pre(u, c) || unmap_caller_next_pre(u, c)
    ||| share_caller_next_pre(u, c) || new_container_next_pre(u, c)
}

pub open spec fn world_enabled(c: CpuId) -> spec_fn(KernelU) -> bool { |u: KernelU| in_world(u, c) && world_next_pre(u, c) }

/// Every cpu inside holds the locks of its syscall, the pagetable locks are consistent, and every filling cpu has its quota.
pub open spec fn world_base_inv(u: KernelU) -> bool {
    &&& new_endpoint_locks_held(u) && new_thread_locks_held(u) && new_process_locks_held(u) && pagetable_locks_consistent(u) && table_ops_vas(u)
    &&& fill_quota(u) && locked_cpus_in_step(u)
    &&& fill_quota_2m(u) && iommu_ops_hold(u) && unmap_callers_hold(u) && ipc_endpoints_hold(u) && share_callers_hold(u) && ipc_pages_hold(u)
    &&& new_container_locks_held(u) && off_cpus_unlocked(u) && outside_progress_none(u)
}

/// The world invariant: the base invariant and the kill invariants.
pub open spec fn world_inv(u: KernelU) -> bool { world_base_inv(u) && kill_world_inv(u) && exit_locks_held(u) && victim_cpus_held(u) }

/// No cpu is inside a syscall or runs a thread that records syscall progress, every Off cpu is unlocked, every pagetable
/// and window is unlocked, and no process is marked, as after boot.
pub open spec fn world_quiescent(u: KernelU) -> bool {
    &&& forall|x: CpuId| #![trigger u.cpu_arr[x as int]] cpu_outside(u, x) && (u.cpu_arr[x as int].state is Off ==> u.cpu_arr[x as int].lock_state is Unlocked)
        && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u, x).syscall_progress is None)
    &&& pagetables_quiescent(u) && kill_quiescent(u)
}

pub proof fn world_quiescent_implies_world_inv(u: KernelU)
    requires world_quiescent(u),
    ensures world_inv(u),
{
    assert forall|c: CpuId| #![trigger table_sharer(u, c)] !table_sharer(u, c) by { if index_valid(NUM_CPUS, c) { assert(cpu_outside(u, c)); } };
    pagetables_quiescent_implies_locks_consistent(u);
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_kill(u, c) implies kill_holds(u, c) by { assert(cpu_outside(u, c)); };
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_exit(u, c) implies exit_holds(u, c) by { assert(cpu_outside(u, c)); };
    assert forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x) implies {
        &&& cpu_outside(u, x) ==> !(u.cpu_arr[x as int].op is InStep)
        &&& !cpu_outside(u, x) && u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u, x).syscall_progress is None
    } by { assert(cpu_outside(u, x)); };
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_iommu(u, c) implies iommu_op_holds(u, c) by { assert(cpu_outside(u, c)); };
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_unmap_caller(u, c) implies unmap_caller_holds(u, c) by { assert(cpu_outside(u, c)); };
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_ipc_endpoint(u, c) implies ipc_endpoint_holds(u, c) by { assert(cpu_outside(u, c)); };
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_share_caller(u, c) implies share_caller_holds(u, c) by { assert(cpu_outside(u, c)); };
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] in_ipc_pages(u, c) implies ipc_pages_holds(u, c) by { assert(cpu_outside(u, c)); };
    assert forall|x: CpuId| #![trigger u.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && !cpu_outside(u, x)
        && u.ctn_mp.dom().contains(u.cpu_arr[x as int].owning_ctn) && u.ctn_mp[u.cpu_arr[x as int].owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
        implies u.ctn_mp[u.cpu_arr[x as int].owning_ctn].write_owner is Some by { assert(cpu_outside(u, x)); };
}

/// A world step keeps every other cpu, and `d` is outside every syscall or inside the one of the step's family after it.
pub proof fn world_step_implies_others_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), world_inv(u), world_label(l), world_post_allowed(u, u2, l, d), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d),
        env_label(l) && (u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d }) || !index_valid(NUM_CPUS, d) && !cpu_outside(u, d))
            ==> tlbs_only_changed(u, u2),
{
    if traced_label(l) { traced_step_implies_others_kept(u, u2, l, d); }
    else if alloc_label(l) { alloc_step_implies_frame(u, u2, l, d); }
    else if new_thread_label(l) { new_thread_step_implies_others_kept(u, u2, l, d); }
    else if cpu_label(l) { cpu_step_implies_frame(u, u2, l, d); }
    else if pci_label(l) { pci_step_implies_frame(u, u2, l, d); }
    else if schedule_label(l) { schedule_step_implies_frame(u, u2, l, d); }
    else if split_merge_label(l) { split_merge_step_implies_frame(u, u2, l, d); }
    else if kill_label(l) || kc_label(l) { kill_step_implies_others_kept(u, u2, l, d); }
    else if share_caller_step(u, l, d) { share_caller_step_implies_frame(u, u2, l, d); }
    else if ipc_pages_step(u, l, d) { ipc_pages_step_implies_frame(u, u2, l, d); }
    else if new_container_step(u, l, d) { new_container_step_implies_others_kept(u, u2, l, d); }
    else if reply_dangling_label(l) { reply_dangling_step_implies_d_frame(u, u2, l, d); kill_d_frame_implies_others_kept(u, u2, d); }
    else if new_process_label(l) { new_process_step_implies_not_downgrader(u, u2, l, d); new_process_step_implies_others_kept(u, u2, l, d); }
    else if exit_label(l) { exit_step_implies_others_kept(u, u2, l, d); }
    else if offline_label(l) { offline_step_implies_frame(u, u2, l, d); }
    else if ipc_label(l) { ipc_step_implies_frame(u, u2, l, d); }
    else if call_reply_label(l) { call_reply_step_implies_frame(u, u2, l, d); }
    else if map_1g_label(l) { map_1g_step_implies_frame(u, u2, l, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_frame(u, u2, l, d); }
    else if map_2m_label(l) { map_2m_step_implies_frame(u, u2, l, d); }
    else if iommu_label(l) { iommu_step_implies_frame(u, u2, l, d); }
    else if unmap_caller_label(l) { unmap_caller_step_implies_frame(u, u2, l, d); }
    else if ipc_endpoint_label(l) { ipc_endpoint_step_implies_frame(u, u2, l, d); }
    else { env_step_implies_frame(u, u2, l, d); }
}

/// Every cpu write-locked by itself other than `d` was so before and is kept, and `d`, write-locked by itself after the
/// step, runs inside its kernel step: before the step it was outside or inside a syscall, or it is the cpu of a running
/// victim, which stays write-held by its killer.
proof fn op_in_step_kept_implies_locked_cpus_in_step(u: KernelU, u2: KernelU, d: CpuId)
    requires
        locked_cpus_in_step(u), others_kept(u, u2, d), op_in_step_kept(u, u2, d) || cpu_held_victim(u2, d), cpu_locks_frame(u, u2, d),
        victim_cpus_held(u), cpu_held_victim(u, d) ==> u2.cpu_arr[d as int].lock_state != (LockStateU::WriteLocked { writer: d }),
    ensures locked_cpus_in_step(u2),
{
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && u2.cpu_arr[x as int].lock_state == (LockStateU::WriteLocked { writer: x })
        implies u2.cpu_arr[x as int].op is InStep by {
        assert(u.cpu_arr[x as int] == u.cpu_arr[x as int]);
        if x != d { assert(!victim_cpu_of(u, x, d)); assert(cpu_kept(u, u2, x)); }
    };
}

/// The cpu `d` of a running victim, which another cpu write-holds, is inside no syscall, so only an environment event steps
/// it, which keeps it so.
proof fn held_victim_step_is_env(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), world_inv(u), world_label(l), world_post_allowed(u, u2, l, d), labeled_step(l, u, u2, d), cpu_held_victim(u, d),
    ensures
        env_label(l) && victim_env_frame(u, u2, d),
{
    if traced_label(l) { traced_step_implies_others_kept(u, u2, l, d); }
    else if alloc_label(l) { alloc_step_implies_frame(u, u2, l, d); }
    else if new_thread_label(l) { new_thread_step_implies_others_kept(u, u2, l, d); }
    else if cpu_label(l) { cpu_step_implies_frame(u, u2, l, d); }
    else if pci_label(l) { pci_step_implies_frame(u, u2, l, d); }
    else if schedule_label(l) { schedule_step_implies_frame(u, u2, l, d); }
    else if split_merge_label(l) { split_merge_step_implies_frame(u, u2, l, d); }
    else if kill_label(l) || kc_label(l) { kill_step_implies_own_post(u, u2, l, d); }
    else if share_caller_step(u, l, d) { share_caller_step_implies_frame(u, u2, l, d); }
    else if ipc_pages_step(u, l, d) { ipc_pages_step_implies_frame(u, u2, l, d); }
    else if new_container_step(u, l, d) { new_container_step_implies_others_kept(u, u2, l, d); }
    else if reply_dangling_label(l) { reply_dangling_step_implies_own_post(u, u2, l, d); }
    else if new_process_label(l) { new_process_step_implies_others_kept(u, u2, l, d); }
    else if exit_label(l) { exit_step_implies_own_post(u, u2, l, d); }
    else if offline_label(l) { offline_step_implies_frame(u, u2, l, d); }
    else if ipc_label(l) { ipc_step_implies_frame(u, u2, l, d); }
    else if call_reply_label(l) { call_reply_step_implies_frame(u, u2, l, d); }
    else if map_1g_label(l) { map_1g_step_implies_frame(u, u2, l, d); }
    else if pci_bar_label(l) { pci_bar_step_implies_frame(u, u2, l, d); }
    else if map_2m_label(l) { map_2m_step_implies_frame(u, u2, l, d); }
    else if iommu_label(l) { iommu_step_implies_frame(u, u2, l, d); }
    else if unmap_caller_label(l) { unmap_caller_step_implies_frame(u, u2, l, d); }
    else if ipc_endpoint_label(l) { ipc_endpoint_step_implies_frame(u, u2, l, d); }
    else { env_step_implies_frame(u, u2, l, d); }
}

/// An environment event of the cpu of a running victim keeps the base invariant: it changes that cpu's mode and its thread's
/// registers, and that cpu is inside no syscall before or after.
proof fn victim_env_step_implies_world_inv_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), world_base_inv(u), victim_cpus_held(u), victim_env_frame(u, u2, d), empty_held_procs_kept(u, u2, d), kill_frame(u, u2, d),
        iommu_tables_kept(u, u2, d), off_cpus_frame(u, u2, d), outside_progress_none(u2), cpu_locks_frame(u, u2, d),
    ensures world_base_inv(u2),
{
    off_cpus_frame_implies_unlocked_kept(u, u2, d);
    op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
    object_locks_same_implies_foreign_holds_kept(u, u2, d);
    frame_implies_new_endpoint_locks_held_kept(u, u2, d);
    frame_implies_new_thread_locks_held_kept(u, u2, d);
    frame_implies_new_process_locks_held_kept(u, u2, d);
    tables_kept_implies_table_invariants_kept(u, u2, d);
    tables_kept_implies_fill_quota_kept(u, u2, d);
    tables_kept_implies_fill_quota_2m_kept(u, u2, d);
    frame_implies_iommu_ops_hold_kept(u, u2, d);
    kill_frames_implies_held_threads_kept(u, u2, d);
    frame_implies_unmap_callers_hold_kept(u, u2, d);
    frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    frame_implies_new_container_locks_held_kept(u, u2, d);
}

/// A world step keeps every cpu that another cpu write-holds marked, outside a kernel step, and running a thread without
/// progress: a held cpu keeps its lock, mark, thread, and mode but at its own environment events, which keep them so; the
/// only step that makes a cpu write-held by another is the kill's mark step, from an unlocked cpu, whose thread therefore
/// records no progress.
proof fn world_step_implies_victim_cpus_held_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kernel_u_ownership_wf(u2), world_inv(u), labeled_step(l, u, u2, d), cpu_frame(u, u2, l, d),
        cpu_held_victim(u, d) ==> victim_env_frame(u, u2, d) || u2.cpu_arr[d as int].lock_state is Unlocked,
    ensures victim_cpus_held(u2),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_running_thread_cpu_wf);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && u2.cpu_arr[x as int].lock_state is WriteLocked
        && u2.cpu_arr[x as int].lock_state->WriteLocked_writer != x implies cpu_held_victim(u2, x) && u2.cpu_arr[x as int].being_killed by {
        assert(u.cpu_arr[x as int] == u.cpu_arr[x as int]);
        if u2.cpu_arr[x as int].lock_state == u.cpu_arr[x as int].lock_state {
            assert(cpu_held_victim(u, x) && u.cpu_arr[x as int].being_killed);
            if x != d {
                let t = u.cpu_arr[x as int].current_thrd->Some_0;
                assert(u.thrd_mp.dom().contains(t) && u.thrd_mp[t].state == (ThreadState::RUNNING { cpu_id: x }));
                assert(u2.cpu_arr[x as int].current_thrd == Some(t));
                assert(u2.thrd_mp.dom().contains(t));
            }
        } else {
            assert(l is KillProcessMarkCpu);
            reveal(kill_process_mark_running_victim_cpu_step);
            let v = kill_process_stage(u, d)->Thread_thrd_ptr;
            assert(u.cpu_arr[x as int].lock_state is Unlocked);
            assert(u.cpu_arr[x as int].current_thrd == Some(v));
        }
    };
}

/// A step that changes only the TLBs keeps the base invariant.
proof fn tlbs_only_changed_implies_world_inv_kept(u: KernelU, u2: KernelU)
    requires world_base_inv(u), tlbs_only_changed(u, u2),
    ensures world_base_inv(u2),
{
    tlbs_only_changed_implies_table_invariants_kept(u, u2);
    tlbs_only_changed_implies_call_holds_kept(u, u2);
    tlbs_only_changed_implies_creation_locks_held_kept(u, u2);
}

/// A step that changes only the TLBs keeps the table invariants and what every sharer holds.
proof fn tlbs_only_changed_implies_table_invariants_kept(u: KernelU, u2: KernelU)
    requires world_base_inv(u), tlbs_only_changed(u, u2),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), new_process_locks_held(u2), new_container_locks_held(u2),
{
    tlbs_only_changed_implies_table_locks_held_kept(u, u2);
    tlbs_only_changed_implies_table_ops_kept(u, u2);
    tlbs_only_changed_implies_sharers_kept(u, u2);
    tlbs_only_changed_implies_fill_quotas_kept(u, u2);
}

/// A step that changes only the TLBs keeps the lock holders of every present pagetable.
proof fn tlbs_only_changed_implies_table_locks_held_kept(u: KernelU, u2: KernelU)
    requires pagetable_locks_consistent(u), tlbs_only_changed(u, u2),
    ensures forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) ==> table_locks_held_by_ops_at(u2, p),
{
    assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp);
    assert(u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
    assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) implies table_locks_held_by_ops_at(u2, p) by {
        assert(u.prc_mp.dom().contains(p) && u.prc_mp[p].pt is Some);
        assert(table_present(u, p));
        assert(table_locks_held_by_ops_at(u, p));
        assert forall|w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)] table_windows(u2, p).dom().contains(w) implies window_held_by_op(u2, p, w) by {
            assert(table_windows(u, p).dom().contains(w) && window_held_by_op(u, p, w));
        };
    };
}

/// A step that changes only the TLBs keeps what every table op holds, its shape, and its VA progress.
proof fn tlbs_only_changed_implies_table_ops_kept(u: KernelU, u2: KernelU)
    requires pagetable_locks_consistent(u), table_ops_vas(u), tlbs_only_changed(u, u2),
    ensures forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) ==> table_op_holds_locks(u2, c) && table_op_shape(u2, c) && table_op_vas(u2, c),
{
    assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp);
    assert(u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) implies table_op_holds_locks(u2, c) && table_op_shape(u2, c) && table_op_vas(u2, c) by {
        assert(table_op(u, c));
        assert(table_op_holds_locks(u, c) && table_op_shape(u, c) && table_op_vas(u, c));
        assert(cur_thread(u2, c) == cur_thread(u, c) && table_progress(u2, c) == table_progress(u, c) && table_proc(u2, c) == table_proc(u, c));
        assert(table_pagetable(u2, c) == table_pagetable(u, c));
        assert(op_holds_range_windows(u2, c));
        assert(table_op_holds_locks(u2, c));
        assert(table_op_shape(u2, c));
    };
}

/// A step that changes only the TLBs keeps what every sharer holds and its VA progress.
proof fn tlbs_only_changed_implies_sharers_kept(u: KernelU, u2: KernelU)
    requires pagetable_locks_consistent(u), table_ops_vas(u), new_process_locks_held(u), new_container_locks_held(u), tlbs_only_changed(u, u2),
    ensures
        forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c)
            ==> sharer_holds_tables(u2, c) && sharer_vas(u2, c) && new_process_holds(u2, c) && new_container_holds(u2, c),
{
    assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp);
    assert(u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
    assert forall|c: CpuId| #![trigger table_sharer(u2, c)] table_sharer(u2, c) implies sharer_holds_tables(u2, c) && sharer_vas(u2, c) && new_process_holds(u2, c)
        && new_container_holds(u2, c) by {
        assert(table_sharer(u, c));
        assert(sharer_holds_tables(u, c) && sharer_vas(u, c) && new_process_holds(u, c) && new_container_holds(u, c));
        assert(op_holds_range_windows(u2, c));
    };
}

/// A step that changes only the TLBs keeps the fill quotas of `mmap_4k` and `mmap_2m`.
proof fn tlbs_only_changed_implies_fill_quotas_kept(u: KernelU, u2: KernelU)
    requires fill_quota(u), fill_quota_2m(u), tlbs_only_changed(u, u2),
    ensures fill_quota(u2), fill_quota_2m(u2),
{
    assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp);
    assert(u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_at(u2, c) by { assert(table_op(u, c)); };
    assert forall|c: CpuId| #![trigger table_op(u2, c)] table_op(u2, c) && table_filling(u2, c) implies fill_quota_2m_at(u2, c) by { assert(table_op(u, c)); };
}

/// A step that changes only the TLBs keeps what every cpu inside an IOMMU, `unmap_caller_4k`, IPC, or sharing call holds.
proof fn tlbs_only_changed_implies_call_holds_kept(u: KernelU, u2: KernelU)
    requires world_base_inv(u), tlbs_only_changed(u, u2),
    ensures iommu_ops_hold(u2), unmap_callers_hold(u2), ipc_endpoints_hold(u2), share_callers_hold(u2), ipc_pages_hold(u2),
{
    assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp);
    assert(u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_iommu(u2, c) implies iommu_op_holds(u2, c) by { assert(in_iommu(u, c)); };
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_unmap_caller(u2, c) implies unmap_caller_holds(u2, c) by { assert(in_unmap_caller(u, c)); };
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_ipc_endpoint(u2, c) implies ipc_endpoint_holds(u2, c) by { assert(in_ipc_endpoint(u, c)); };
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_share_caller(u2, c) implies share_caller_holds(u2, c) by { assert(in_share_caller(u, c)); };
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_ipc_pages(u2, c) implies ipc_pages_holds(u2, c) by {
        assert(in_ipc_pages(u, c) && ipc_pages_holds(u, c));
        let i = choose|i: EndpointIdx| #[trigger] ipc_pages_channel_held(u, c, i);
        assert(ipc_pages_channel_held(u2, c, i));
    };
}

/// A step that changes only the TLBs keeps the endpoint and thread creation lock holds, the locked cpus in their step, the unlocked Off cpus, and no progress
/// outside a call.
proof fn tlbs_only_changed_implies_creation_locks_held_kept(u: KernelU, u2: KernelU)
    requires world_base_inv(u), tlbs_only_changed(u, u2),
    ensures new_endpoint_locks_held(u2), new_thread_locks_held(u2), locked_cpus_in_step(u2), off_cpus_unlocked(u2), outside_progress_none(u2),
{
    assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp);
    assert(u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
}

/// A step of a one-step family keeps the base invariant.
proof fn single_step_frame_implies_world_inv_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), world_base_inv(u), victim_cpus_held(u), single_step_frame(u, u2, d), empty_held_procs_kept(u, u2, d), kill_frame(u, u2, d),
        iommu_tables_kept(u, u2, d), off_cpus_frame(u, u2, d), outside_progress_none(u2), cpu_locks_frame(u, u2, d),
    ensures world_base_inv(u2),
{
    off_cpus_frame_implies_unlocked_kept(u, u2, d);
    op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
    single_step_frame_implies_foreign_holds_kept(u, u2, d);
    frame_implies_new_endpoint_locks_held_kept(u, u2, d);
    frame_implies_new_thread_locks_held_kept(u, u2, d);
    frame_implies_new_process_locks_held_kept(u, u2, d);
    tables_kept_implies_table_invariants_kept(u, u2, d);
    tables_kept_implies_fill_quota_kept(u, u2, d);
    tables_kept_implies_fill_quota_2m_kept(u, u2, d);
    frame_implies_iommu_ops_hold_kept(u, u2, d);
    kill_frames_implies_held_threads_kept(u, u2, d);
    frame_implies_unmap_callers_hold_kept(u, u2, d);
    frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    frame_implies_new_container_locks_held_kept(u, u2, d);
}

/// A step of `d` that keeps every other cpu, every foreign hold, the kill frame, and every IOMMU table another cpu holds,
/// after which the table invariants hold, `d` is in no syscall with its own holder clause but an IOMMU call or
/// `unmap_caller_4k`, and holds what that call needs, keeps the world invariant. The steps of the 1G, PCI BAR, 2M, IOMMU,
/// and `unmap_caller_4k` families are such steps.
proof fn table_family_step_implies_world_inv_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), world_inv(u), others_kept(u, u2, d), op_in_step_kept(u, u2, d), foreign_holds_kept(u, u2, d), kill_frame(u, u2, d),
        iommu_tables_kept(u, u2, d), pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d),
        in_iommu(u2, d) ==> iommu_op_holds(u2, d), in_unmap_caller(u2, d) ==> unmap_caller_holds(u2, d), in_ipc_endpoint(u2, d) ==> ipc_endpoint_holds(u2, d),
        in_share_caller(u2, d) ==> share_caller_holds(u2, d), in_ipc_pages(u2, d) ==> ipc_pages_holds(u2, d), !in_new_container(u2, d),
        off_cpus_frame(u, u2, d), outside_progress_none(u2), cpu_locks_frame(u, u2, d), cpu_held_victim(u, d) ==> u2.cpu_arr[d as int].lock_state != (LockStateU::WriteLocked { writer: d }),
    ensures world_base_inv(u2), kill_world_inv(u2), exit_locks_held(u2),
{
    off_cpus_frame_implies_unlocked_kept(u, u2, d);
    kill_frame_implies_empty_held_procs_kept(u, u2, d);
    frame_implies_new_container_locks_held_kept(u, u2, d);
    op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
    frame_implies_new_endpoint_locks_held_kept(u, u2, d);
    frame_implies_new_thread_locks_held_kept(u, u2, d);
    kill_frame_implies_empty_held_procs_kept(u, u2, d);
    frame_implies_new_process_locks_held_kept(u, u2, d);
    kill_frame_implies_held_procs_kept(u, u2, d);
    frame_implies_exit_locks_held_kept(u, u2, d);
    frame_implies_iommu_ops_hold_kept(u, u2, d);
    kill_frames_implies_held_threads_kept(u, u2, d);
    frame_implies_unmap_callers_hold_kept(u, u2, d);
    frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    kill_frame_implies_kill_world_inv_kept(u, u2, d);
}

/// A kill step keeps the base invariant: the killer is outside every other syscall, and the tables are kept or change only
/// at the empty target.
proof fn kill_step_implies_world_base_inv_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), world_inv(u), kc_allowed(u), kill_label(l) || kc_label(l), labeled_step(l, u, u2, d),
        off_cpus_frame(u, u2, d), outside_progress_none(u2), cpu_locks_frame(u, u2, d), !cpu_held_victim(u, d),
    ensures world_base_inv(u2), kill_world_inv(u2), others_kept(u, u2, d),
{
    off_cpus_frame_implies_unlocked_kept(u, u2, d);
    kill_step_implies_kill_world_inv_kept(u, u2, l, d);
    assert(!table_op(u, d) && !table_op(u2, d) && !in_new_endpoint(u2, d) && !in_new_thread(u2, d) && !table_sharer(u, d) && !table_sharer(u2, d));
    frame_implies_new_endpoint_locks_held_kept(u, u2, d);
    frame_implies_new_thread_locks_held_kept(u, u2, d);
    kill_d_frame_implies_empty_held_procs_kept(u, u2, d);
    frame_implies_new_process_locks_held_kept(u, u2, d);
    new_process_locks_held_implies_sharer_children_held(u);
    op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
    if tables_kept(u, u2) && table_killer(u2, d) == table_killer(u, d) && (table_killer(u, d) ==> table_killer_proc(u2, d) == table_killer_proc(u, d)) {
        tables_kept_implies_table_invariants_kept(u, u2, d);
        tables_kept_implies_fill_quota_kept(u, u2, d);
        tables_kept_implies_fill_quota_2m_kept(u, u2, d);
    } else {
        kill_target_table_step_implies_table_invariants_kept(u, u2, d, kill_process_target(u, d));
    }
    kill_d_frame_implies_iommu_tables_kept(u, u2, d);
    frame_implies_iommu_ops_hold_kept(u, u2, d);
    kill_frames_implies_held_threads_kept(u, u2, d);
    frame_implies_unmap_callers_hold_kept(u, u2, d);
    frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    kill_step_implies_d_frame(u, u2, l, d);
    kill_d_frame_implies_others_kept(u, u2, d);
    frame_implies_new_container_locks_held_kept(u, u2, d);
}

/// An exit step keeps the base invariant: the exiting cpu is outside every other syscall, and the tables are kept or
/// change only at its own process.
proof fn exit_step_implies_world_base_inv_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), world_inv(u), exit_label(l), labeled_step(l, u, u2, d), off_cpus_frame(u, u2, d), outside_progress_none(u2),
        cpu_locks_frame(u, u2, d), !cpu_held_victim(u, d),
    ensures world_base_inv(u2), kill_world_inv(u2), exit_locks_held(u2), others_kept(u, u2, d),
{
    off_cpus_frame_implies_unlocked_kept(u, u2, d);
    exit_step_implies_kill_world_inv_kept(u, u2, l, d);
    assert(!table_op(u, d) && !table_op(u2, d) && !in_new_endpoint(u2, d) && !in_new_thread(u2, d) && !table_sharer(u, d) && !table_sharer(u2, d));
    frame_implies_new_endpoint_locks_held_kept(u, u2, d);
    frame_implies_new_thread_locks_held_kept(u, u2, d);
    kill_d_frame_implies_empty_held_procs_kept(u, u2, d);
    frame_implies_new_process_locks_held_kept(u, u2, d);
    new_process_locks_held_implies_sharer_children_held(u);
    op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
    if tables_kept(u, u2) && table_killer(u2, d) == table_killer(u, d) && (table_killer(u, d) ==> table_killer_proc(u2, d) == table_killer_proc(u, d)) {
        tables_kept_implies_table_invariants_kept(u, u2, d);
        tables_kept_implies_fill_quota_kept(u, u2, d);
        tables_kept_implies_fill_quota_2m_kept(u, u2, d);
    } else {
        kill_target_table_step_implies_table_invariants_kept(u, u2, d, u.cpu_arr[d as int].current_prc->Some_0);
    }
    kill_d_frame_implies_iommu_tables_kept(u, u2, d);
    frame_implies_iommu_ops_hold_kept(u, u2, d);
    kill_frames_implies_held_threads_kept(u, u2, d);
    frame_implies_unmap_callers_hold_kept(u, u2, d);
    frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    exit_step_implies_d_frame(u, u2, l, d);
    kill_d_frame_implies_others_kept(u, u2, d);
    frame_implies_new_container_locks_held_kept(u, u2, d);
}

/// A step of the dangling-caller reply path keeps the world invariant: it holds no process, keeps every page table, and
/// changes, besides its cpu and running thread, what a killed-thread reclaim step changes.
proof fn reply_dangling_step_implies_world_inv_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), world_inv(u), reply_dangling_label(l), labeled_step(l, u, u2, d), off_cpus_frame(u, u2, d),
        outside_progress_none(u2), cpu_locks_frame(u, u2, d), cpu_held_victim(u, d) ==> u2.cpu_arr[d as int].lock_state != (LockStateU::WriteLocked { writer: d }),
    ensures world_base_inv(u2), kill_world_inv(u2), exit_locks_held(u2),
{
    off_cpus_frame_implies_unlocked_kept(u, u2, d);
    reply_dangling_step_implies_own_post(u, u2, l, d);
    kill_d_frame_implies_others_kept(u, u2, d);
    kill_d_frame_implies_held_procs_kept(u, u2, d);
    kill_d_frame_implies_empty_held_procs_kept(u, u2, d);
    assert(!in_exit(u2, d) && !in_kill(u2, d) && !in_exit(u, d) && !in_kill(u, d));
    kill_d_frame_outside_kill_implies_killed_ctns_held(u, u2, d);
    frame_implies_exit_locks_held_kept(u, u2, d);
    assert forall|c: CpuId| #![trigger u2.cpu_arr[c as int]] in_kill(u2, c) implies kill_holds(u2, c) by {};
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) implies {
        &&& cpu_outside(u2, x) ==> !(u2.cpu_arr[x as int].op is InStep)
        &&& !cpu_outside(u2, x) && u2.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x }) || cur_thread(u2, x).syscall_progress is None
    } by {};
    assert(!table_op(u, d) && !table_op(u2, d) && !in_new_endpoint(u2, d) && !in_new_thread(u2, d) && !table_sharer(u, d) && !table_sharer(u2, d));
    assert(!table_killer(u, d) && !table_killer(u2, d));
    frame_implies_new_endpoint_locks_held_kept(u, u2, d);
    frame_implies_new_thread_locks_held_kept(u, u2, d);
    frame_implies_new_process_locks_held_kept(u, u2, d);
    op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
    tables_kept_implies_table_invariants_kept(u, u2, d);
    tables_kept_implies_fill_quota_kept(u, u2, d);
    tables_kept_implies_fill_quota_2m_kept(u, u2, d);
    kill_d_frame_implies_iommu_tables_kept(u, u2, d);
    frame_implies_iommu_ops_hold_kept(u, u2, d);
    kill_frames_implies_held_threads_kept(u, u2, d);
    frame_implies_unmap_callers_hold_kept(u, u2, d);
    frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    frame_implies_new_container_locks_held_kept(u, u2, d);
}

/// A world step keeps every cpu outside every syscall running a thread without progress: another cpu keeps its running
/// thread and, by `progress_frame`, that thread's progress, and `d` either keeps both or ends without progress.
proof fn world_step_implies_outside_progress_none_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), world_inv(u), world_label(l), world_post_allowed(u, u2, l, d), labeled_step(l, u, u2, d), cpu_frame(u, u2, l, d),
    ensures outside_progress_none(u2),
{
    reveal(kernel_u_cpu_ownership_wf);
    world_step_implies_others_kept(u, u2, l, d);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && !(u2.cpu_arr[x as int].lock_state is WriteLocked)
        && u2.cpu_arr[x as int].current_thrd is Some && u2.thrd_mp.dom().contains(u2.cpu_arr[x as int].current_thrd->Some_0)
        implies cur_thread(u2, x).syscall_progress is None by {
        if x != d && victim_cpu_step(u, u2, x, d) {
        } else if x != d {
            assert(cpu_kept(u, u2, x));
            assert(u.cpu_arr[x as int] == u.cpu_arr[x as int]);
            let t = u.cpu_arr[x as int].current_thrd->Some_0;
            assert(u.thrd_mp[t].state == (ThreadState::RUNNING { cpu_id: x }));
        } else if l is CpuOfflineCheckRelease {
            offline_step_implies_frame(u, u2, l, d);
        } else {
            let t2 = u2.cpu_arr[d as int].current_thrd->Some_0;
            assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
            if u.thrd_mp.dom().contains(t2) { assert(thread_wf_at(u.thrd_mp[t2])); }
        }
    };
}

/// Every world step keeps the world invariant.
pub proof fn world_step_implies_world_inv_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), kernel_u_ownership_wf(u2), world_inv(u), world_label(l), world_post_allowed(u, u2, l, d), labeled_step(l, u, u2, d),
    ensures world_inv(u2),
{
    world_step_implies_cpu_frame(u, u2, l, d);
    if cpu_held_victim(u, d) { held_victim_step_is_env(u, u2, l, d); }
    world_step_implies_outside_progress_none_kept(u, u2, l, d);
    world_step_implies_world_inv_core_kept(u, u2, l, d);
    world_step_implies_victim_cpus_held_kept(u, u2, l, d);
}

/// Every world step keeps the base, kill, and exit invariants.
proof fn world_step_implies_world_inv_core_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), world_inv(u), world_label(l), world_post_allowed(u, u2, l, d), labeled_step(l, u, u2, d),
        off_cpus_frame(u, u2, d), cpu_locks_frame(u, u2, d), outside_progress_none(u2),
        cpu_held_victim(u, d) ==> env_label(l) && victim_env_frame(u, u2, d),
    ensures world_base_inv(u2), kill_world_inv(u2), exit_locks_held(u2),
{
    off_cpus_frame_implies_unlocked_kept(u, u2, d);
    if kill_label(l) || kc_label(l) {
        kill_step_implies_world_base_inv_kept(u, u2, l, d);
        kill_step_implies_kill_world_inv_kept(u, u2, l, d);
        kill_d_frame_implies_held_procs_kept(u, u2, d);
        kill_d_frame_implies_empty_held_procs_kept(u, u2, d);
        assert(!in_exit(u2, d));
        frame_implies_exit_locks_held_kept(u, u2, d);
        return;
    }
    if exit_label(l) {
        exit_step_implies_world_base_inv_kept(u, u2, l, d);
        return;
    }
    if reply_dangling_label(l) {
        reply_dangling_step_implies_world_inv_kept(u, u2, l, d);
        return;
    }
    world_step_implies_others_kept(u, u2, l, d);
    if share_caller_step(u, l, d) {
        share_caller_step_implies_frame(u, u2, l, d);
        share_caller_step_implies_kill_frame(u, u2, l, d);
        share_caller_step_implies_own_holds(u, u2, l, d);
        share_caller_step_implies_table_invariants_kept(u, u2, l, d);
        object_locks_same_implies_foreign_holds_kept(u, u2, d);
        table_family_step_implies_world_inv_kept(u, u2, d);
        return;
    }
    if ipc_pages_step(u, l, d) {
        ipc_pages_step_implies_frame(u, u2, l, d);
        ipc_pages_step_implies_kill_frame(u, u2, l, d);
        ipc_pages_step_implies_own_holds(u, u2, l, d);
        ipc_pages_step_implies_table_invariants_kept(u, u2, l, d);
        table_family_step_implies_world_inv_kept(u, u2, d);
        return;
    }
    if map_1g_label(l) || pci_bar_label(l) || map_2m_label(l) || iommu_label(l) || unmap_caller_label(l) {
        if map_1g_label(l) {
            map_1g_step_implies_frame(u, u2, l, d);
            map_1g_step_implies_kill_frame(u, u2, l, d);
            map_1g_step_implies_table_invariants_kept(u, u2, l, d);
        } else if pci_bar_label(l) {
            pci_bar_step_implies_frame(u, u2, l, d);
            pci_bar_step_implies_kill_frame(u, u2, l, d);
            pci_bar_step_implies_table_invariants_kept(u, u2, l, d);
        } else if map_2m_label(l) {
            map_2m_step_implies_frame(u, u2, l, d);
            map_2m_step_implies_kill_frame(u, u2, l, d);
            map_2m_step_implies_table_invariants_kept(u, u2, l, d);
        } else if iommu_label(l) {
            iommu_step_implies_frame(u, u2, l, d);
            iommu_step_implies_kill_frame(u, u2, l, d);
            iommu_step_implies_own_holds(u, u2, l, d);
            iommu_step_implies_table_invariants_kept(u, u2, l, d);
        } else {
            unmap_caller_step_implies_frame(u, u2, l, d);
            unmap_caller_step_implies_kill_frame(u, u2, l, d);
            unmap_caller_step_implies_own_holds(u, u2, l, d);
            unmap_caller_step_implies_table_invariants_kept(u, u2, l, d);
        }
        if !iommu_label(l) { object_locks_same_implies_foreign_holds_kept(u, u2, d); }
        assert(!in_new_endpoint(u2, d) && !in_new_thread(u2, d) && !in_new_process(u2, d) && !in_exit(u2, d));
        assert(iommu_label(l) || !in_iommu(u2, d));
        assert(unmap_caller_label(l) || !in_unmap_caller(u2, d));
        assert(!in_ipc_endpoint(u2, d));
        table_family_step_implies_world_inv_kept(u, u2, d);
        return;
    }
    if ipc_endpoint_label(l) {
        ipc_endpoint_step_implies_frame(u, u2, l, d);
        ipc_endpoint_step_implies_own_holds(u, u2, l, d);
        object_locks_same_implies_foreign_holds_kept(u, u2, d);
        tables_kept_implies_table_invariants_kept(u, u2, d);
        tables_kept_implies_fill_quota_kept(u, u2, d);
        tables_kept_implies_fill_quota_2m_kept(u, u2, d);
        table_family_step_implies_world_inv_kept(u, u2, d);
        return;
    }
    if traced_label(l) {
        traced_step_implies_new_endpoint_locks_held_kept(u, u2, l, d);
        traced_step_implies_others_kept(u, u2, l, d);
        traced_step_implies_foreign_holds_kept(u, u2, l, d);
        frame_implies_new_thread_locks_held_kept(u, u2, d);
        traced_step_implies_pagetable_locks_consistent_kept(u, u2, l, d);
        traced_step_implies_table_ops_vas_kept(u, u2, l, d);
        traced_step_implies_fill_quota_kept(u, u2, l, d);
        op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
        traced_step_implies_kill_frame(u, u2, l, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_process_locks_held_kept(u, u2, d);
        kill_frame_implies_held_procs_kept(u, u2, d);
        assert(!in_exit(u2, d));
        frame_implies_exit_locks_held_kept(u, u2, d);
        traced_step_implies_fill_quota_2m_kept(u, u2, l, d);
        traced_step_implies_iommu_tables_kept(u, u2, l, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_container_locks_held_kept(u, u2, d);
        frame_implies_iommu_ops_hold_kept(u, u2, d);
        kill_frames_implies_held_threads_kept(u, u2, d);
        frame_implies_unmap_callers_hold_kept(u, u2, d);
        frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    } else if env_label(l) {
        env_step_implies_frame(u, u2, l, d);
        env_step_implies_kill_frame(u, u2, l, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        if cpu_held_victim(u, d) {
            env_offline_ipc_step_implies_iommu_tables_kept(u, u2, l, d);
            victim_env_step_implies_world_inv_kept(u, u2, d);
        } else if cpu_outside(u, d) {
            env_offline_ipc_step_implies_iommu_tables_kept(u, u2, l, d);
            single_step_frame_implies_world_inv_kept(u, u2, d);
        } else {
            assert(u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d }) || !index_valid(NUM_CPUS, d)) by {
                assert(u.cpu_arr[d as int] == u.cpu_arr[d as int]);
            };
            tlbs_only_changed_implies_world_inv_kept(u, u2);
        }
        kill_frame_implies_held_procs_kept(u, u2, d);
        if u.cpu_arr[d as int].lock_state == (LockStateU::WriteLocked { writer: d }) {
            assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp && u2.prc_mp == u.prc_mp);
            assert(u2.ctn_mp == u.ctn_mp && u2.edp_mp == u.edp_mp);
            if in_exit(u, d) { exit_holds_at(u, d); }
        }
        object_locks_same_implies_foreign_holds_kept(u, u2, d);
        frame_implies_exit_locks_held_kept(u, u2, d);
    } else if offline_label(l) {
        offline_step_implies_frame(u, u2, l, d);
        op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
        object_locks_same_implies_foreign_holds_kept(u, u2, d);
        assert(!in_new_endpoint(u2, d) && !in_new_thread(u2, d) && !in_new_process(u2, d) && !in_exit(u2, d) && !table_op(u, d) && !table_op(u2, d));
        assert(!table_sharer(u, d) && !table_sharer(u2, d) && !table_killer(u, d) && !table_killer(u2, d));
        frame_implies_new_endpoint_locks_held_kept(u, u2, d);
        frame_implies_new_thread_locks_held_kept(u, u2, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_process_locks_held_kept(u, u2, d);
        tables_kept_implies_table_invariants_kept(u, u2, d);
        tables_kept_implies_fill_quota_kept(u, u2, d);
        tables_kept_implies_fill_quota_2m_kept(u, u2, d);
        kill_frame_implies_held_procs_kept(u, u2, d);
        frame_implies_exit_locks_held_kept(u, u2, d);
        env_offline_ipc_step_implies_iommu_tables_kept(u, u2, l, d);
        frame_implies_iommu_ops_hold_kept(u, u2, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_container_locks_held_kept(u, u2, d);
        kill_frames_implies_held_threads_kept(u, u2, d);
        frame_implies_unmap_callers_hold_kept(u, u2, d);
        frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    } else if new_container_step(u, l, d) {
        new_container_step_implies_others_kept(u, u2, l, d);
        op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
        new_container_step_implies_frame(u, u2, l, d);
        frame_implies_new_endpoint_locks_held_kept(u, u2, d);
        frame_implies_new_thread_locks_held_kept(u, u2, d);
        new_container_step_implies_kill_frame(u, u2, l, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_process_locks_held_kept(u, u2, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_container_locks_held_kept(u, u2, d);
        new_container_step_implies_table_invariants_kept(u, u2, l, d);
        kill_frame_implies_held_procs_kept(u, u2, d);
        frame_implies_exit_locks_held_kept(u, u2, d);
        frame_implies_iommu_ops_hold_kept(u, u2, d);
        kill_frames_implies_held_threads_kept(u, u2, d);
        frame_implies_unmap_callers_hold_kept(u, u2, d);
        frame_implies_ipc_endpoints_hold_kept(u, u2, d);
        frame_implies_share_callers_hold_kept(u, u2, d);
        frame_implies_ipc_pages_hold_kept(u, u2, d);
    } else if new_process_label(l) {
        new_process_step_implies_not_downgrader(u, u2, l, d);
        new_process_step_implies_others_kept(u, u2, l, d);
        op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
        new_process_step_implies_frame(u, u2, l, d);
        frame_implies_new_endpoint_locks_held_kept(u, u2, d);
        frame_implies_new_thread_locks_held_kept(u, u2, d);
        new_process_step_implies_kill_frame(u, u2, l, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_process_locks_held_kept(u, u2, d);
        new_process_step_implies_table_invariants_kept(u, u2, l, d);
        kill_frame_implies_held_procs_kept(u, u2, d);
        assert(!in_exit(u2, d));
        frame_implies_exit_locks_held_kept(u, u2, d);
        new_process_step_implies_iommu_tables_kept(u, u2, l, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_container_locks_held_kept(u, u2, d);
        frame_implies_iommu_ops_hold_kept(u, u2, d);
        kill_frames_implies_held_threads_kept(u, u2, d);
        frame_implies_unmap_callers_hold_kept(u, u2, d);
        frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
    } else if new_thread_label(l) {
        new_thread_step_implies_others_kept(u, u2, l, d);
        op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
        new_thread_step_implies_frame(u, u2, l, d);
        frame_implies_new_endpoint_locks_held_kept(u, u2, d);
        frame_implies_new_thread_locks_held_kept(u, u2, d);
        new_thread_step_implies_kill_frame(u, u2, l, d);
        tables_kept_implies_table_invariants_kept(u, u2, d);
        tables_kept_implies_fill_quota_kept(u, u2, d);
        tables_kept_implies_fill_quota_2m_kept(u, u2, d);
        new_thread_step_implies_iommu_tables_kept(u, u2, l, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_container_locks_held_kept(u, u2, d);
        frame_implies_iommu_ops_hold_kept(u, u2, d);
        kill_frames_implies_held_threads_kept(u, u2, d);
        frame_implies_unmap_callers_hold_kept(u, u2, d);
        frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_process_locks_held_kept(u, u2, d);
        kill_frame_implies_held_procs_kept(u, u2, d);
        assert(!in_exit(u2, d));
        frame_implies_exit_locks_held_kept(u, u2, d);
    } else if split_merge_label(l) {
        split_merge_step_implies_frame(u, u2, l, d);
        op_in_step_kept_implies_locked_cpus_in_step(u, u2, d);
        object_locks_same_implies_foreign_holds_kept(u, u2, d);
        frame_implies_new_endpoint_locks_held_kept(u, u2, d);
        frame_implies_new_thread_locks_held_kept(u, u2, d);
        split_merge_step_implies_kill_frame(u, u2, l, d);
        tables_kept_implies_table_invariants_kept(u, u2, d);
        tables_kept_implies_fill_quota_kept(u, u2, d);
        tables_kept_implies_fill_quota_2m_kept(u, u2, d);
        one_step_families_implies_iommu_tables_kept(u, u2, l, d);
        frame_implies_iommu_ops_hold_kept(u, u2, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_container_locks_held_kept(u, u2, d);
        kill_frames_implies_held_threads_kept(u, u2, d);
        frame_implies_unmap_callers_hold_kept(u, u2, d);
        frame_implies_ipc_endpoints_hold_kept(u, u2, d);
    frame_implies_share_callers_hold_kept(u, u2, d);
    frame_implies_ipc_pages_hold_kept(u, u2, d);
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        frame_implies_new_process_locks_held_kept(u, u2, d);
        kill_frame_implies_held_procs_kept(u, u2, d);
        assert(!in_exit(u2, d));
        frame_implies_exit_locks_held_kept(u, u2, d);
    } else {
        if alloc_label(l) { alloc_step_implies_frame(u, u2, l, d); alloc_step_implies_kill_frame(u, u2, l, d); }
        else if cpu_label(l) { cpu_step_implies_frame(u, u2, l, d); cpu_step_implies_kill_frame(u, u2, l, d); }
        else if pci_label(l) { pci_step_implies_frame(u, u2, l, d); pci_step_implies_kill_frame(u, u2, l, d); }
        else if ipc_label(l) { ipc_step_implies_frame(u, u2, l, d); }
        else if call_reply_label(l) { call_reply_step_implies_frame(u, u2, l, d); call_reply_step_implies_kill_frame(u, u2, l, d); }
        else { schedule_step_implies_frame(u, u2, l, d); schedule_step_implies_kill_frame(u, u2, l, d); }
        if ipc_label(l) || call_reply_label(l) { env_offline_ipc_step_implies_iommu_tables_kept(u, u2, l, d); } else { one_step_families_implies_iommu_tables_kept(u, u2, l, d); }
        kill_frame_implies_empty_held_procs_kept(u, u2, d);
        single_step_frame_implies_world_inv_kept(u, u2, d);
        single_step_frame_implies_foreign_holds_kept(u, u2, d);
        kill_frame_implies_held_procs_kept(u, u2, d);
        assert(!in_exit(u2, d));
        frame_implies_exit_locks_held_kept(u, u2, d);
    }
    kill_frame_implies_kill_world_inv_kept(u, u2, d);
}

/// The world invariant at `i` holds at every later index of a world behaviour.
pub proof fn world_behavior_implies_world_inv_kept(b: Execution<Snap>, i: nat, k: nat)
    requires world_behavior(b), i <= k, world_inv(b(i).u),
    ensures world_inv(b(k).u),
    decreases k - i,
{
    if k > i {
        let j = (k - 1) as nat;
        world_behavior_implies_world_inv_kept(b, i, j);
        assert(world_step(b(j), b(j + 1)) && world_step(b(k), b(k + 1)));
        world_step_implies_world_inv_kept(b(j).u, b(k).u, b(j).label, b(j).cpu);
    }
}

/// Property (a), never blocked: under the world invariant a cpu inside a world syscall has an enabled next step.
pub proof fn world_inv_implies_never_blocked(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), world_inv(u), in_world(u, c),
    ensures world_next_pre(u, c),
{
    if in_offline_check(u, c) { in_offline_check_implies_release_enabled(u, c); if !cpu_offline_check_release_step_pre(u, c) { assert(traced_next_pre(u, c)); } }
    else if in_new_endpoint(u, c) { new_endpoint_locks_held_implies_finish_enabled(u, c); }
    else if in_unmap_4k(u, c) { table_invariants_implies_unmap_4k_never_blocked(u, c); }
    else if in_mmap_4k(u, c) { table_invariants_implies_mmap_4k_never_blocked(u, c); }
    else if in_new_thread(u, c) { new_thread_locks_held_implies_finish_enabled(u, c); }
    else if in_map_1g(u, c) { table_invariants_implies_map_1g_never_blocked(u, c); }
    else if in_pci_bar(u, c) { table_invariants_implies_pci_bar_never_blocked(u, c); }
    else if in_map_2m(u, c) { table_invariants_implies_map_2m_never_blocked(u, c); }
    else if in_iommu(u, c) { invariants_implies_iommu_never_blocked(u, c); }
    else if in_unmap_caller(u, c) { invariants_implies_unmap_caller_never_blocked(u, c); }
    else if in_share_caller(u, c) { invariants_implies_share_caller_never_blocked(u, c); }
    else if in_new_container(u, c) {
        assert(table_sharer(u, c) && new_container_holds(u, c) && sharer_holds_tables(u, c) && sharer_vas(u, c));
        new_container_holds_implies_next_pre(u, c);
    }
    else { new_process_invariants_implies_next_pre(u, c); }
}

/// Property (a) over a behaviour from a quiescent start.
pub proof fn world_quiescent_behavior_implies_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_world(b(k).u, c),
    ensures world_next_pre(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    world_inv_implies_never_blocked(b(k).u, c);
}

/// Property (a) for `kill_process` and `kill_container` over a behaviour from a quiescent start: a cpu inside a kill whose
/// wanted locks are free has an enabled kill step.
pub proof fn world_quiescent_behavior_implies_kill_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_kill(b(k).u, c), kill_wanted_free(b(k).u, c),
    ensures kill_enabled(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    assert(kc_allowed(b(k).u));
    kill_world_inv_wanted_free_implies_kill_enabled(b(k).u, c);
}

/// Property (a) for `kill_container` over a behaviour from a quiescent start: a cpu inside a container kill, at any of its
/// stages, whose wanted locks are free has an enabled kill step (`kill_wanted_free` names, for its container stages, the
/// first child container, the root process, the target's cpu set, and its lowest cpu, and, at its
/// process stage, what it names for `kill_process`).
pub proof fn world_quiescent_behavior_implies_kill_container_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_kill(b(k).u, c), kill_ctn(b(k).u, c), kill_wanted_free(b(k).u, c),
    ensures kill_enabled(b(k).u, c),
{ world_quiescent_behavior_implies_kill_never_blocked(b, k, c); }

/// For a process killer the container labels that `kill_enabled` admits are never enabled: their pres require an unlocked
/// cpu or `KillContainer` progress. So for `kill_process` the conclusion of `world_quiescent_behavior_implies_kill_never_blocked`
/// is that of round 8, a `kill_process` step.
pub proof fn process_killer_enabled_implies_kill_label_enabled(u: KernelU, c: CpuId)
    requires in_kill(u, c), !kill_ctn(u, c), kill_enabled(u, c),
    ensures exists|l: StepLabel, u2: KernelU| #[trigger] labeled_step(l, u, u2, c) && kill_label(l),
{
    let (l, u2) = choose|l: StepLabel, u2: KernelU| #[trigger] labeled_step(l, u, u2, c) && (kill_label(l) || kc_label(l));
    if kc_label(l) {
        reveal(kill_container_middle_step_pre); reveal(kill_container_enter_step_pre); reveal(kill_container_exit_step_pre);
        match l {
            StepLabel::KillContainerEnter { .. } => {},
            StepLabel::KillContainerFinish => { assert(cur_thread(u, c).syscall_progress->Some_0 is KillContainer); },
            _ => { assert(cur_thread(u, c).syscall_progress->Some_0 is KillContainer); },
        }
    }
}

/// Property (a) for `thread_exit` over a behaviour from a quiescent start: an exiting cpu whose wanted objects are free has
/// an enabled exit step.
pub proof fn world_quiescent_behavior_implies_exit_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_exit(b(k).u, c), exit_wanted_free(b(k).u, c),
    ensures exit_enabled(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    exit_holds_at(b(k).u, c);
    exit_holds_wanted_free_implies_enabled(b(k).u, c);
}

/// Property (a) for the killed-thread reclaim steps of a kill (`thread_exit` has none since round 36) over a behaviour from
/// a quiescent start: a cpu that may reclaim (inside a kill that walks processes, away from its own process) and
/// write-holds a killed thread of the container it reclaims in that no process lists, whose wanted objects are free, has an
/// enabled reclaim step.
pub proof fn world_quiescent_behavior_implies_reclaim_never_blocked(b: Execution<Snap>, k: nat, c: CpuId, t: RwLockThreadPtr)
    requires world_behavior(b), world_quiescent(b(0).u), reclaimer(b(k).u, c), reclaim_held(b(k).u, c, t), reclaim_wanted_free(b(k).u, t),
    ensures reclaim_enabled(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    reclaim_wanted_free_implies_reclaim_enabled(b(k).u, c, t);
}

/// Property (a) for the endpoint transfer over a behaviour from a quiescent start: a cpu inside the transfer whose payload
/// endpoint is unlocked has its finish step enabled.
pub proof fn world_quiescent_behavior_implies_ipc_endpoint_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_ipc_endpoint(b(k).u, c), ipc_endpoint_wanted_free(b(k).u, c),
    ensures ipc_endpoint_exit_step_pre(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    ipc_endpoints_hold_wanted_free_implies_finish_enabled(b(k).u, c);
}

/// Property (a) for the pages transfer over a behaviour from a quiescent start: a cpu inside the transfer whose wanted locks
/// are free has an enabled step.
pub proof fn world_quiescent_behavior_implies_ipc_pages_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_ipc_pages(b(k).u, c), ipc_pages_wanted_free(b(k).u, c),
    ensures ipc_pages_next_pre(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    invariants_wanted_free_implies_ipc_pages_enabled(b(k).u, c);
}

/// Property (a) for container creation over a behaviour from a quiescent start: a cpu inside container creation has an
/// enabled step.
pub proof fn world_quiescent_behavior_implies_new_container_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_new_container(b(k).u, c),
    ensures new_container_next_pre(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    let u = b(k).u;
    assert(table_sharer(u, c) && new_container_holds(u, c) && sharer_holds_tables(u, c) && sharer_vas(u, c));
    new_container_holds_implies_next_pre(u, c);
}

/// Property (a) for the dangling-caller reply path over a behaviour from a quiescent start: a cpu inside it has its release
/// step enabled.
pub proof fn world_quiescent_behavior_implies_reply_dangling_never_blocked(b: Execution<Snap>, k: nat, c: CpuId)
    requires world_behavior(b), world_quiescent(b(0).u), in_reply_dangling(b(k).u, c),
    ensures ipc_reply_wake_take_over_step_pre(b(k).u, c),
{
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, k);
    assert(world_step(b(k), b(k + 1)));
    in_reply_dangling_implies_free_enabled(b(k).u, c);
}

/// One world syscall invocation with its arguments, by family.
pub ghost enum WorldCall {
    Traced(PilotCall), Alloc(AllocCall), NewThread(NewThreadCall), Cpu(CpuCall), Pci(PciCall), Schedule(ScheduleCall), SplitMerge(SplitMergeCall), NewProcess(NewProcessCall),
    Offline(OfflineCall), Ipc(IpcCall), CallReply(CallReplyCall), Map1g(Map1gCall), PciBar(PciBarCall), Map2m(Map2mCall), Iommu(IommuCall),
    UnmapCaller(UnmapCallerCall), ShareCaller(ShareCallerCall), NewContainer(NewContainerCall),
}

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it.
pub open spec fn world_call_trace_ok(call: WorldCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    match call {
        WorldCall::Traced(x) => call_trace_ok(x, t, c),
        WorldCall::Alloc(x) => alloc_call_trace_ok(x, t, c),
        WorldCall::NewThread(x) => new_thread_call_trace_ok(x, t, c),
        WorldCall::Cpu(x) => cpu_call_trace_ok(x, t, c),
        WorldCall::Pci(x) => pci_call_trace_ok(x, t, c),
        WorldCall::Schedule(x) => schedule_call_trace_ok(x, t, c),
        WorldCall::SplitMerge(x) => split_merge_call_trace_ok(x, t, c),
        WorldCall::NewProcess(x) => new_process_call_trace_ok(x, t, c),
        WorldCall::Offline(x) => offline_call_trace_ok(x, t, c),
        WorldCall::Ipc(x) => ipc_call_trace_ok(x, t, c),
        WorldCall::CallReply(x) => call_reply_call_trace_ok(x, t, c),
        WorldCall::Map1g(x) => map_1g_call_trace_ok(x, t, c),
        WorldCall::PciBar(x) => pci_bar_call_trace_ok(x, t, c),
        WorldCall::Map2m(x) => map_2m_call_trace_ok(x, t, c),
        WorldCall::Iommu(x) => iommu_call_trace_ok(x, t, c),
        WorldCall::UnmapCaller(x) => unmap_caller_call_trace_ok(x, t, c),
        WorldCall::ShareCaller(x) => share_caller_call_trace_ok(x, t, c),
        WorldCall::NewContainer(x) => new_container_call_trace_ok(x, t, c),
    }
}

/// The most own steps one invocation of `call` records.
pub open spec fn world_call_bound(call: WorldCall) -> nat {
    match call {
        WorldCall::Traced(x) => call_bound(x),
        WorldCall::Alloc(x) => alloc_call_bound(x),
        WorldCall::NewThread(x) => new_thread_call_bound(x),
        WorldCall::Cpu(x) => cpu_call_bound(x),
        WorldCall::Pci(x) => pci_call_bound(x),
        WorldCall::Schedule(x) => schedule_call_bound(x),
        WorldCall::SplitMerge(x) => split_merge_call_bound(x),
        WorldCall::NewProcess(x) => new_process_call_bound(x),
        WorldCall::Offline(x) => offline_call_bound(x),
        WorldCall::Ipc(x) => ipc_call_bound(x),
        WorldCall::CallReply(x) => call_reply_call_bound(x),
        WorldCall::Map1g(x) => map_1g_call_bound(x),
        WorldCall::PciBar(x) => pci_bar_call_bound(x),
        WorldCall::Map2m(x) => map_2m_call_bound(x),
        WorldCall::Iommu(x) => iommu_call_bound(x),
        WorldCall::UnmapCaller(x) => unmap_caller_call_bound(x),
        WorldCall::ShareCaller(x) => share_caller_call_bound(x),
        WorldCall::NewContainer(x) => new_container_call_bound(x),
    }
}

pub proof fn world_call_trace_ok_implies_len_bounded(call: WorldCall, t: Seq<KernelStep>, c: CpuId)
    requires world_call_trace_ok(call, t, c),
    ensures t.len() <= world_call_bound(call),
{
    match call {
        WorldCall::Traced(x) => call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Alloc(x) => alloc_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::NewThread(x) => new_thread_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Cpu(x) => cpu_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Pci(x) => pci_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Schedule(x) => schedule_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::SplitMerge(x) => split_merge_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::NewProcess(x) => new_process_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Offline(x) => offline_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Ipc(x) => ipc_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::CallReply(x) => call_reply_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Map1g(x) => map_1g_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::PciBar(x) => pci_bar_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Map2m(x) => map_2m_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::Iommu(x) => iommu_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::UnmapCaller(x) => unmap_caller_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::ShareCaller(x) => share_caller_call_trace_ok_implies_len_bounded(x, t, c),
        WorldCall::NewContainer(x) => new_container_call_trace_ok_implies_len_bounded(x, t, c),
    }
}

/// `p` is a prefix of a complete trace of `call` on `c`.
pub open spec fn world_call_prefix_ok(call: WorldCall, p: Seq<KernelStep>, c: CpuId) -> bool {
    exists|t: Seq<KernelStep>| #[trigger] world_call_trace_ok(call, t, c) && p.len() <= t.len() && p == t.subrange(0, p.len() as int)
}

/// What a step of another cpu must leave alone for `c` inside a world syscall: its cpu entry, and its running thread when
/// that records progress or `c` write-holds it; a cpu inside the offline check holds no thread, which other cpus may lock.
pub open spec fn world_slice(u: KernelU, c: CpuId) -> (CpuU, Option<ThreadU>) {
    (u.cpu_arr[c as int], if u.cpu_arr[c as int].current_thrd is Some && (cur_thread(u, c).syscall_progress is Some || cur_thread(u, c).lock_state == (LockStateU::WriteLocked { writer: c })) { Some(cur_thread(u, c)) } else { None })
}

/// Index `k` is a syscall step of `c`: `c` takes it and it is no environment event.
pub open spec fn call_step(b: Execution<Snap>, c: CpuId, k: nat) -> bool { b(k).cpu == c && !env_label(b(k).label) }

/// The syscall steps of `c` at the indices `i..j` as a trace.
pub open spec fn call_trace(b: Execution<Snap>, c: CpuId, i: nat, j: nat) -> Seq<KernelStep>
    decreases j - i,
{
    if j <= i { Seq::empty() }
    else {
        let k = (j - 1) as nat;
        call_trace(b, c, i, k) + if call_step(b, c, k) { seq![KernelStep { old_u: b(k).u, new_u: b(j).u }] } else { Seq::empty() }
    }
}

/// The number of syscall steps of `c` at the indices `i..j`.
pub open spec fn call_steps(b: Execution<Snap>, c: CpuId, i: nat, j: nat) -> nat
    decreases j - i,
{
    if j <= i { 0 } else { call_steps(b, c, i, (j - 1) as nat) + if call_step(b, c, (j - 1) as nat) { 1nat } else { 0nat } }
}

pub proof fn call_trace_len_implies_call_steps(b: Execution<Snap>, c: CpuId, i: nat, j: nat)
    ensures call_trace(b, c, i, j).len() == call_steps(b, c, i, j),
    decreases j - i,
{ if j > i { call_trace_len_implies_call_steps(b, c, i, (j - 1) as nat); } }

pub proof fn no_call_step_implies_call_steps_zero(b: Execution<Snap>, c: CpuId, i: nat, j: nat)
    requires forall|k: nat| #![trigger b(k)] i <= k < j ==> !call_step(b, c, k),
    ensures call_steps(b, c, i, j) == 0,
    decreases j - i,
{ if j > i { no_call_step_implies_call_steps_zero(b, c, i, (j - 1) as nat); } }

pub proof fn call_steps_split_implies_sum(b: Execution<Snap>, c: CpuId, i: nat, j: nat, k: nat)
    requires i <= j <= k,
    ensures call_steps(b, c, i, k) == call_steps(b, c, i, j) + call_steps(b, c, j, k),
    decreases k - j,
{ if k > j { call_steps_split_implies_sum(b, c, i, j, (k - 1) as nat); } }

/// Labels that are syscall steps.
pub open spec fn call_label() -> spec_fn(StepLabel) -> bool { |l: StepLabel| !env_label(l) }

/// The syscall steps of `c` from its entry step at `e`, while it stays inside a world syscall, are a prefix of one complete
/// trace of `call`; environment events that `c` takes meanwhile, TLB fills, are not part of the call.
pub open spec fn world_invocation_conformant(b: Execution<Snap>, c: CpuId, call: WorldCall, e: nat) -> bool {
    forall|j: nat| #![trigger call_trace(b, c, e, j)]
        e < j && (forall|k: nat| #![trigger b(k)] e < k < j ==> in_world(b(k).u, c)) ==> world_call_prefix_ok(call, call_trace(b, c, e, j), c)
}

/// Some step of `c` is enabled at every index from `i` at which `c` is inside a world syscall.
pub open spec fn world_never_blocked_from(b: Execution<Snap>, c: CpuId, i: nat) -> bool {
    forall|k: nat| #![trigger b(k)] i <= k && in_world(b(k).u, c) ==> world_next_pre(b(k).u, c)
}

/// A world step that is not a syscall step of `c`, a step of another cpu or an environment event, keeps the cpu entry and
/// running thread of `c` inside a world syscall.
pub proof fn world_noncall_step_implies_cpu_slice_unchanged(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, c: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), world_inv(u), world_label(l), world_post_allowed(u, u2, l, d), labeled_step(l, u, u2, d), in_world(u, c), d != c || env_label(l),
    ensures world_slice(u2, c) == world_slice(u, c),
{
    world_step_implies_others_kept(u, u2, l, d);
    if d != c { assert(cpu_kept(u, u2, c)); } else { assert(u2.cpu_arr == u.cpu_arr && u2.thrd_mp == u.thrd_mp); }
}

/// While `c` stays inside after entering `call` at `e`, it has taken at most `world_call_bound(call)` syscall steps since `e`.
pub proof fn world_invocation_conformant_implies_call_steps_bounded(b: Execution<Snap>, c: CpuId, call: WorldCall, e: nat, j: nat)
    requires world_invocation_conformant(b, c, call, e), e < j, forall|k: nat| #![trigger b(k)] e < k < j ==> in_world(b(k).u, c),
    ensures call_steps(b, c, e, j) <= world_call_bound(call),
{
    assert(world_call_prefix_ok(call, call_trace(b, c, e, j), c));
    let t = choose|t: Seq<KernelStep>| #[trigger] world_call_trace_ok(call, t, c) && call_trace(b, c, e, j).len() <= t.len()
        && call_trace(b, c, e, j) == t.subrange(0, call_trace(b, c, e, j).len() as int);
    world_call_trace_ok_implies_len_bounded(call, t, c);
    call_trace_len_implies_call_steps(b, c, e, j);
}

/// From `t`, while `c` has taken no syscall step since `i` and its slice is the one at `i`, weak fairness finds the first
/// syscall step of `c` at or after `t`.
proof fn world_fair_enabled_slice_implies_first_call_step(b: Execution<Snap>, c: CpuId, fair: spec_fn(nat) -> nat, i: nat, t: nat) -> (s: nat)
    requires
        world_behavior(b), in_world(b(i).u, c), i <= t <= fair(i), weakly_fair_witness(b, c, world_enabled(c), call_label(), fair),
        forall|k: nat| #![trigger b(k)] i <= k ==> world_inv(b(k).u),
        forall|k: nat| #![trigger b(k)] i <= k && world_slice(b(k).u, c) == world_slice(b(i).u, c) ==> world_next_pre(b(k).u, c),
        forall|k: nat| #![trigger b(k)] i <= k < t ==> !call_step(b, c, k) && world_slice(b(k).u, c) == world_slice(b(i).u, c),
        world_slice(b(t).u, c) == world_slice(b(i).u, c),
    ensures
        t <= s <= fair(i), call_step(b, c, s), world_slice(b(s).u, c) == world_slice(b(i).u, c), in_world(b(s).u, c),
        forall|k: nat| #![trigger b(k)] i <= k < s ==> !call_step(b, c, k) && world_slice(b(k).u, c) == world_slice(b(i).u, c),
    decreases fair(i) - t,
{
    assert(in_world(b(t).u, c));
    if call_step(b, c, t) { t }
    else {
        assert(fair(i) == fair(i));
        assert(t < fair(i)) by { if t == fair(i) { assert(world_next_pre(b(t).u, c)); } };
        assert(world_step(b(t), b(t + 1)) && world_inv(b(t).u));
        world_noncall_step_implies_cpu_slice_unchanged(b(t).u, b(t + 1).u, b(t).label, b(t).cpu, c);
        world_fair_enabled_slice_implies_first_call_step(b, c, fair, i, t + 1)
    }
}

/// Property (b), bounded own steps: a cpu `c` that entered `call` at `e`, conforms to the call's trace specification, is
/// inside from `e + 1` to `i`, is never blocked from `i`, and is weakly fair for syscall steps, leaves at the returned `s`
/// within `world_call_bound(call)` syscall steps since `e`, staying inside from `i` to `s`.
pub proof fn world_conformant_never_blocked_fair_implies_leaves_within_call_bound(b: Execution<Snap>, c: CpuId, call: WorldCall, e: nat,
    fair: spec_fn(nat) -> nat, i: nat) -> (s: nat)
    requires
        world_behavior(b), world_inv(b(i).u), world_invocation_conformant(b, c, call, e), e < i,
        forall|k: nat| #![trigger b(k)] e < k <= i ==> in_world(b(k).u, c), world_never_blocked_from(b, c, i),
        weakly_fair_witness(b, c, world_enabled(c), call_label(), fair),
    ensures
        i <= s, call_step(b, c, s), !in_world(b(s + 1).u, c), call_steps(b, c, e, s + 1) <= world_call_bound(call),
        forall|k: nat| #![trigger b(k)] i <= k <= s ==> in_world(b(k).u, c),
    decreases world_call_bound(call) - call_steps(b, c, e, i),
{
    world_invocation_conformant_implies_call_steps_bounded(b, c, call, e, i);
    assert forall|k: nat| #![trigger b(k)] i <= k implies world_inv(b(k).u) by { world_behavior_implies_world_inv_kept(b, i, k); };
    assert forall|k: nat| #![trigger b(k)] i <= k && world_slice(b(k).u, c) == world_slice(b(i).u, c) implies world_next_pre(b(k).u, c) by { assert(in_world(b(k).u, c)); };
    let s0 = world_fair_enabled_slice_implies_first_call_step(b, c, fair, i, i);
    assert forall|k: nat| #![trigger b(k)] e < k < s0 + 1 implies in_world(b(k).u, c) by { if k > i { assert(world_slice(b(k).u, c) == world_slice(b(i).u, c)); } };
    world_invocation_conformant_implies_call_steps_bounded(b, c, call, e, s0 + 1);
    no_call_step_implies_call_steps_zero(b, c, i, s0);
    call_steps_split_implies_sum(b, c, e, i, s0);
    if !in_world(b(s0 + 1).u, c) {
        assert forall|k: nat| #![trigger b(k)] i <= k <= s0 implies in_world(b(k).u, c) by { assert(world_slice(b(k).u, c) == world_slice(b(i).u, c)); };
        s0
    } else {
        assert forall|k: nat| #![trigger b(k)] e < k <= s0 + 1 implies in_world(b(k).u, c) by { if k > i && k <= s0 { assert(world_slice(b(k).u, c) == world_slice(b(i).u, c)); } };
        assert(world_inv(b(s0 + 1).u));
        let s = world_conformant_never_blocked_fair_implies_leaves_within_call_bound(b, c, call, e, fair, s0 + 1);
        assert forall|k: nat| #![trigger b(k)] i <= k <= s implies in_world(b(k).u, c) by { if k <= s0 { assert(world_slice(b(k).u, c) == world_slice(b(i).u, c)); } };
        s
    }
}

/// Properties (a) and (b) together from a quiescent start: a cpu `c` weakly fair for syscall steps that entered `call` at
/// `e`, conforms to the call's trace specification, and is inside from `e + 1` to `i`, leaves within
/// `world_call_bound(call)` syscall steps since `e`.
pub proof fn world_quiescent_conformant_fair_implies_leaves_within_call_bound(b: Execution<Snap>, c: CpuId, call: WorldCall, e: nat,
    fair: spec_fn(nat) -> nat, i: nat) -> (s: nat)
    requires
        world_behavior(b), world_quiescent(b(0).u), world_invocation_conformant(b, c, call, e), e < i,
        forall|k: nat| #![trigger b(k)] e < k <= i ==> in_world(b(k).u, c),
        weakly_fair_witness(b, c, world_enabled(c), call_label(), fair),
    ensures i <= s, call_step(b, c, s), !in_world(b(s + 1).u, c), call_steps(b, c, e, s + 1) <= world_call_bound(call),
{
    assert forall|k: nat| #![trigger b(k)] i <= k && in_world(b(k).u, c) implies world_next_pre(b(k).u, c) by {
        world_quiescent_behavior_implies_never_blocked(b, k, c);
    };
    world_quiescent_implies_world_inv(b(0).u);
    world_behavior_implies_world_inv_kept(b, 0, i);
    world_conformant_never_blocked_fair_implies_leaves_within_call_bound(b, c, call, e, fair, i)
}
} // verus!
