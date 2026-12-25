//! Round 8: a cpu inside `kill_process` whose wanted locks are free has an enabled kill step. Each stage names the step the
//! code takes and the state it leads to.
use vstd::prelude::*;
use crate::*;
use crate::kc_kernel::*;
use crate::frame::*;
use crate::family_kill::*;
use crate::kill_container::*;
use veriflat_syscall_kill_process::syscall_kill_container::syscall_kill_container_spec::*;
use veriflat_syscall_kill_process::syscall_kill_process::syscall_kill_process_spec::*;
use veriflat_noninterference::ni_kill_empty::*;
use crate::family_exit::*;
use crate::reclaim_enabled::*;

verus! {
/// The killer's thread moved to `process` at `stage`.
pub open spec fn kill_moved(u: KernelU, c: CpuId, process: RwLockProcessPtr, stage: KillStage) -> Map<RwLockThreadPtr, ThreadU> {
    u.thrd_mp.insert(kill_killer(u, c), kill_process_killer_at(u, c, process, stage))
}

/// Back on its own process, the killer finishes.
proof fn kill_own_implies_finish_enabled(u: KernelU, c: CpuId)
    requires victim_cpus_held(u), kernel_u_ownership_wf(u), in_kill(u, c), kill_holds(u, c), kill_walking(u, c), kill_process_target(u, c) == kill_own(u, c),
    ensures kill_enabled(u, c),
{
    progress_cpu_self_held(u, c);
    assert(kill_walk_holds(u, c));
    reveal(kill_process_exit_step_pre); reveal(kill_process_exit_step); reveal(kernel_u_cpu_ownership_wf);
    let cpu = u.cpu_arr[c as int];
    let pp = kill_own(u, c);
    let k = cpu.current_thrd->Some_0;
    let u2 = KernelU {
        cpu_arr: u.cpu_arr.update(c as int, CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu }),
        prc_mp: u.prc_mp.insert(pp, ProcessU { lock_state: LockStateU::Unlocked, ..u.prc_mp[pp] }),
        thrd_mp: u.thrd_mp.insert(k, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..u.thrd_mp[k] }),
        ..u
    };
    assert(kill_process_stage(u, c) == KillStage::Walk);
    assert(labeled_step(StepLabel::KillProcessFinish, u, u2, c));
}

/// At a walk stage away from its own process the killer descends, marks or leaves dangling a thread, or reclaims.
proof fn kill_walk_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), in_kill(u, c), kill_holds(u, c), kill_wanted_free(u, c), kill_process_target(u, c) != kill_own(u, c),
        kill_process_stage(u, c) is Walk, kill_process_middle_step_pre(u, c), kill_walking(u, c),
    ensures kill_enabled(u, c),
{
    assert(kill_walk_holds(u, c));
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_process_children_wf); reveal(kernel_u_process_ownership_wf);
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let pp = kill_own(u, c);
    assert(kill_process_stage(u, c) == KillStage::Walk);
    proc_wf_at_of(u, tp);
    if t.children.len() > 0 {
        reveal(kill_process_mark_child_step);
        let ch = t.children[0];
        assert(t.children.contains(ch));
        assert(!u.prc_mp[ch].being_killed);
        let u2 = KernelU {
            prc_mp: u.prc_mp.insert(ch, ProcessU { lock_state: LockStateU::WriteLocked { writer: c }, being_killed: true, ..u.prc_mp[ch] }),
            thrd_mp: kill_moved(u, c, ch, KillStage::Walk),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessMarkChild, u, u2, c));
    } else if t.owned_thrds.len() > 0 {
        let v = t.owned_thrds[0];
        let vt = u.thrd_mp[v];
        assert(t.owned_thrds.contains(v));
        assert(u.thrd_mp.dom().contains(v));
        assert(thread_wf_at(vt));
        if vt.state is WAITING_REPLY {
            kill_waiting_victim_implies_enabled(u, c);
        } else {
            reveal(kill_process_mark_thread_step);
            let u2 = KernelU {
                thrd_mp: u.thrd_mp.insert(v, ThreadU { lock_state: LockStateU::WriteLocked { writer: c }, being_killed: true, ..vt })
                    .insert(kill_killer(u, c), kill_process_killer_at(u, c, tp, KillStage::Thread { thrd_ptr: v })),
                ..u
            };
            assert(labeled_step(StepLabel::KillProcessMarkThread, u, u2, c));
        }
    } else if t.zombie {
        reveal(kill_process_start_retire_zombie_step);
        let u2 = KernelU { thrd_mp: kill_moved(u, c, tp, KillStage::Retire), ..u };
        assert(labeled_step(StepLabel::KillProcessZombieRetire, u, u2, c));
    } else {
        reveal(kill_process_lock_table_step);
        let u2 = KernelU {
            prc_mp: u.prc_mp.insert(tp, ProcessU { pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: c }, ..t.pt->Some_0 }), ..t }),
            thrd_mp: kill_moved(u, c, tp, KillStage::Reclaim { flushed: false }),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessLockTable, u, u2, c));
    }
}

/// At a walk stage whose first thread waits for its reply, the killer drops that thread's lowest descriptor, or, with none
/// left, cuts it loose: alone, waking its live caller, or freeing its dead caller.
proof fn kill_waiting_victim_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), in_kill(u, c), kill_holds(u, c), kill_process_target(u, c) != kill_own(u, c),
        kill_process_stage(u, c) is Walk, kill_process_middle_step_pre(u, c), kill_walking(u, c),
        u.prc_mp[kill_process_target(u, c)].children.len() == 0, u.prc_mp[kill_process_target(u, c)].owned_thrds.len() > 0,
        u.thrd_mp[u.prc_mp[kill_process_target(u, c)].owned_thrds[0]].state is WAITING_REPLY, kill_thread_wanted(u, c),
    ensures kill_enabled(u, c),
{
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_thread_caller_wf); reveal(kernel_u_endpoint_ownership_wf);
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let v = t.owned_thrds[0];
    let vt = u.thrd_mp[v];
    assert(t.owned_thrds.contains(v));
    assert(u.thrd_mp.dom().contains(v));
    assert(thread_wf_at(vt));
    assert(kill_process_target_has_thread(u, c));
    exit_first_desc_bounds(vt, 0);
    let i = exit_first_desc(vt, 0);
    let h = kill_process_waiting_victim_held(u, c);
    assert(h.thrd_mp[v] == (ThreadU { lock_state: LockStateU::WriteLocked { writer: c }, ..vt }));
    if i < MAX_NUM_ENDPOINT_DESCRIPTORS {
        let ix = i as EndpointIdx;
        assert(vt.edp_descriptors[ix as int] is Some);
        let e = vt.edp_descriptors[i]->Some_0;
        assert(u.edp_mp.dom().contains(e) && u.edp_mp[e].owning_thrds.contains((v, ix)));
        if u.edp_mp[e].owning_thrds.len() > 1 {
            let u2 = descriptor_dropped_witness(h, c, v, i);
            assert(u2.thrd_mp[v].edp_descriptors[i] != vt.edp_descriptors[i]);
            assert(labeled_step(StepLabel::KillProcessWaitingDescriptorDropped, u, u2, c));
        } else {
            small_set_contains_implies_singleton(u.edp_mp[e].owning_thrds, (v, ix));
            sole_reference_not_waiting_implies_queue_empty(u, e, v, ix);
            assert(u.edp_mp[e].queue =~= Seq::<RwLockThreadPtr>::empty());
            kill_holds_at(u, c);
            assert(u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].quota_4k < usize::MAX) by { reveal(kernel_u_process_quota_room_wf); };
            if reclaim_crediting_killer(h, c) && h.ctn_mp[h.prc_mp[h.cpu_arr[c as int].current_prc->Some_0].owning_ctn].owned_pgs.contains(e) {
                let u2 = endpoint_released_to_killer_witness(h, c, v, i);
                assert(u2.thrd_mp[v].edp_descriptors[i] != vt.edp_descriptors[i]);
                assert(labeled_step(StepLabel::KillProcessWaitingEndpointReleasedToKiller, u, u2, c));
            } else {
                let u2 = endpoint_released_witness(h, c, v, i);
                assert(u2.thrd_mp[v].edp_descriptors[i] != vt.edp_descriptors[i]);
                assert(labeled_step(StepLabel::KillProcessWaitingEndpointReleased, u, u2, c));
            }
        }
    } else if vt.caller is None {
        reveal(kill_process_make_dangling_step);
        let u2 = KernelU {
            prc_mp: u.prc_mp.insert(tp, kill_process_absorb_thread(t, v, vt)),
            thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..vt }),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessDangling, u, u2, c));
    } else {
        let cl = vt.caller->Some_0;
        let ct = u.thrd_mp[cl];
        assert(u.thrd_mp.dom().contains(cl) && ct.state.is_reply_waiting());
        if ct.state is WAITING_REPLY {
            reveal(kill_process_dangling_caller_woken_step);
            let container = u.ctn_mp[ct.owning_ctn];
            let u2 = KernelU {
                ctn_mp: u.ctn_mp.insert(ct.owning_ctn, ContainerU {
                    run_queues: container.run_queues.update(c as int, container.run_queues[c as int].push(cl)), ..container
                }),
                prc_mp: u.prc_mp.insert(tp, kill_process_absorb_thread(t, v, vt)),
                thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..vt })
                    .insert(cl, ThreadU { state: ThreadState::SCHEDULED { cpu_id: c }, callee: None, pending_ret: Some(callee_exited_result(ct.state)), ..ct }),
                ..u
            };
            assert(labeled_step(StepLabel::KillProcessDanglingCallerWoken, u, u2, c));
        } else {
            reveal(kill_process_dangling_caller_freed_step);
            let cut = KernelU {
                prc_mp: u.prc_mp.insert(tp, kill_process_absorb_thread(t, v, vt)),
                thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::DANGLING, lock_state: LockStateU::Unlocked, caller: None, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..vt }),
                ..u
            };
            let u2 = kernel_u_dead_thread_freed(cut, cl, kill_process_refund_process(u, c));
            assert(labeled_step(StepLabel::KillProcessDanglingCallerFreed, u, u2, c));
        }
    }
}

/// After the flush the target releases its PCI functions and write-locks its IOMMU table.
proof fn kill_unown_enabled(u: KernelU, c: CpuId)
    requires
        kill_process_stage(u, c) == (KillStage::Reclaim { flushed: true }), kill_process_reclaim_step_pre(u, c, KillStage::Reclaim { flushed: true }),
        kill_table_cleared(u, c), kill_process_middle_step_pre(u, c),
        u.prc_mp[kill_process_target(u, c)].it is Some ==> u.prc_mp[kill_process_target(u, c)].it->Some_0.lock_state is Unlocked,
    ensures kill_enabled(u, c),
{
    reveal(kernel_u_process_pci_functions_released);
    reveal(kill_process_unown_functions_step);
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let pagetable = t.pt->Some_0;
    let table = u.iommu_root_table;
    let functions = pagetable.pci_functions.dom();
    let u2 = KernelU {
        prc_mp: u.prc_mp.insert(tp, ProcessU {
            pt: Some(PageTableU { pci_functions: Map::empty(), ..pagetable }),
            it: match t.it { Some(x) => Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: c }, did: None, ..x }), None => None },
            ..t
        }),
        iommu_root_table: IommuRootTableU {
            owners: if functions == Set::<PciBdf>::empty() { table.owners } else { pci_owners_after_release(table.owners, functions) },
            attached: if t.it is Some {
                Seq::new(PCI_BUS_COUNT as nat, |bus: int| Seq::new(PCI_DEVICE_COUNT as nat, |device: int| Seq::new(PCI_FUNCTION_COUNT as nat,
                    |function: int| table.attached[bus][device][function] && !functions.contains((bus as usize, device as usize, function as usize)))))
            } else { table.attached },
        },
        iommu_tlb: if t.it is Some && t.it->Some_0.did is Some {
            u.iommu_tlb.insert(t.it->Some_0.did->Some_0, SingleTLB { tlb_4k: Map::empty(), tlb_2m: Map::empty(), tlb_1g: Map::empty() })
        } else { u.iommu_tlb },
        ..u
    };
    assert(labeled_step(StepLabel::KillProcessUnownFunctions, u, u2, c));
}

/// At a thread stage the killer dequeues its victim, forces the cpu running it to idle, kills it as a zombie, or unlinks it once
/// killed.
proof fn kill_thread_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), victim_cpus_held(u), in_kill(u, c), kill_holds(u, c), kill_wanted_free(u, c),
        kill_process_stage(u, c) is Thread, kill_process_middle_step_pre(u, c), kill_walking(u, c),
    ensures kill_enabled(u, c),
{
    assert(kill_walk_holds(u, c));
    reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_wait_wf); reveal(kernel_u_running_thread_cpu_wf); reveal(kernel_u_cpu_ownership_wf);
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let v = kill_process_stage(u, c)->Thread_thrd_ptr;
    let vt = u.thrd_mp[v];
    assert(thread_wf_at(vt));
    if vt.state is SCHEDULED {
        reveal(kill_process_kill_scheduled_victim_step);
        let shard = vt.state->SCHEDULED_cpu_id;
        let container = u.ctn_mp[vt.owning_ctn];
        let u2 = KernelU {
            ctn_mp: u.ctn_mp.insert(vt.owning_ctn, ContainerU {
                run_queues: container.run_queues.update(shard as int, container.run_queues[shard as int].remove_value(v)), ..container
            }),
            thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::KILLED, pending_ret: None, fp: None, ..vt }),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessDequeueScheduled, u, u2, c));
    } else if vt.state.is_endpoint_waiting() {
        reveal(kill_process_kill_waiting_victim_step);
        let ep = vt.blocking_edp_ptr->Some_0;
        let endpoint = u.edp_mp[ep];
        let u2 = KernelU {
            edp_mp: u.edp_mp.insert(ep, EndpointU { queue: endpoint.queue.remove_value(v), ..endpoint }),
            thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::KILLED, blocking_edp_ptr: None, fp: None, ..vt }),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessDequeueEndpoint, u, u2, c));
    } else if vt.state is RUNNING {
        let remote = vt.state->RUNNING_cpu_id;
        let rc = u.cpu_arr[remote as int];
        assert(u.cpu_arr[remote as int].current_thrd == Some(v));
        assert(u.cpu_arr[remote as int] == u.cpu_arr[remote as int]);
        assert(remote != c) by { assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]); };
        if rc.lock_state is Unlocked {
            // The victim's cpu is unlocked and outside a kernel step: the mark step write-locks and marks it.
            reveal(kill_process_mark_running_victim_cpu_step);
            assert(cpu_outside(u, remote));
            let u2 = KernelU { cpu_arr: u.cpu_arr.update(remote as int, CpuU { lock_state: LockStateU::WriteLocked { writer: c }, being_killed: true, ..rc }), ..u };
            assert(labeled_step(StepLabel::KillProcessMarkCpu, u, u2, c));
        } else {
            // `c` write-holds the victim's cpu, marked and outside a kernel step: the cpu-to-idle step.
            reveal(kill_process_kill_running_victim_step);
            assert(rc.lock_state == (LockStateU::WriteLocked { writer: c }));
            assert(cpu_held_victim(u, remote) && rc.being_killed);
            let u2 = KernelU {
                cpu_arr: u.cpu_arr.update(remote as int, CpuU {
                    lock_state: LockStateU::Unlocked, being_killed: false, state: CpuState::Idle, op: CpuOpState::Idle, current_prc: None, current_thrd: None, ..rc
                }),
                thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::KILLED, fp: None, ..vt }),
                ..u
            };
            assert(labeled_step(StepLabel::KillProcessCpuToIdle, u, u2, c));
        }
    } else if vt.state is ZOMBIE {
        reveal(kill_process_kill_zombie_victim_step);
        let u2 = KernelU { thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::KILLED, ..vt }), ..u };
        assert(labeled_step(StepLabel::KillProcessZombieVictim, u, u2, c));
    } else {
        reveal(kill_process_unlink_step);
        assert(vt.state is KILLED);
        let u2 = KernelU {
            prc_mp: u.prc_mp.insert(tp, kill_process_absorb_thread(t, v, vt)),
            thrd_mp: u.thrd_mp.insert(v, ThreadU { state: ThreadState::KILLED, quota_4k: 0, quota_2m: 0, quota_1g: 0, ..vt })
                .insert(kill_killer(u, c), kill_process_killer_at(u, c, tp, KillStage::Walk)),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessUnlink, u, u2, c));
    }
}

/// The quota step from stage `st`, whose next size is `size`.
pub open spec fn kill_quota_witness(u: KernelU, c: CpuId, size: PageSize) -> KernelU {
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let container = u.ctn_mp[t.owning_ctn];
    let killer_prc_ptr = u.cpu_arr[c as int].current_prc->Some_0;
    let kp = u.prc_mp[killer_prc_ptr];
    let to_killer_process = u.thrd_mp[kill_killer(u, c)].syscall_progress->Some_0 is KillProcess && t.owning_ctn == kp.owning_ctn;
    KernelU {
        ctn_mp: if to_killer_process { u.ctn_mp } else { u.ctn_mp.insert(t.owning_ctn, match size {
            PageSize::SZ4k => ContainerU { quota_4k: (container.quota_4k + t.quota_4k) as usize, ..container },
            PageSize::SZ2m => ContainerU { quota_2m: (container.quota_2m + t.quota_2m) as usize, ..container },
            PageSize::SZ1g => ContainerU { quota_1g: (container.quota_1g + t.quota_1g) as usize, ..container },
        }) },
        prc_mp: (if to_killer_process { u.prc_mp.insert(killer_prc_ptr, match size {
            PageSize::SZ4k => ProcessU { quota_4k: (kp.quota_4k + t.quota_4k) as usize, ..kp },
            PageSize::SZ2m => ProcessU { quota_2m: (kp.quota_2m + t.quota_2m) as usize, ..kp },
            PageSize::SZ1g => ProcessU { quota_1g: (kp.quota_1g + t.quota_1g) as usize, ..kp },
        }) } else { u.prc_mp }).insert(tp, match size {
            PageSize::SZ4k => ProcessU { quota_4k: 0, ..t },
            PageSize::SZ2m => ProcessU { quota_2m: 0, ..t },
            PageSize::SZ1g => ProcessU { quota_1g: 0, ..t },
        }),
        thrd_mp: kill_moved(u, c, tp, KillStage::Quota { returned: size }),
        ..u
    }
}

/// While its tables are held the killer hides, flushes, removes an IOMMU leaf, returns quota, or unlocks.
proof fn kill_reclaim_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), in_kill(u, c), kill_holds(u, c), kill_wanted_free(u, c), kill_stage_reclaiming(kill_process_stage(u, c)),
        kill_process_middle_step_pre(u, c), kill_walking(u, c),
    ensures kill_enabled(u, c),
{
    reveal(kernel_u_process_iommu_leaf_removed);
    assert(kill_walk_holds(u, c));
    reveal(kernel_u_process_ownership_wf);
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let st = kill_process_stage(u, c);
    assert(u.ctn_mp.dom().contains(t.owning_ctn));
    if st == (KillStage::Reclaim { flushed: false }) {
        if kill_process_flush_step_pre(u, c) {
            reveal(kill_process_record_flush_step);
            let u2 = KernelU { thrd_mp: kill_moved(u, c, tp, KillStage::Reclaim { flushed: true }), ..u };
            assert(labeled_step(StepLabel::KillProcessFlushed, u, u2, c));
        } else {
            reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden);
            let o = t.pt->Some_0;
            assert(o.mapping_4k.restrict(o.mapping_4k.dom()) =~= o.mapping_4k);
            assert(o.mapping_2m.restrict(o.mapping_2m.dom()) =~= o.mapping_2m);
            assert(o.mapping_1g.restrict(o.mapping_1g.dom()) =~= o.mapping_1g);
            assert(o.pt_window_locks.restrict(o.pt_window_locks.dom()) =~= o.pt_window_locks);
            assert(u.prc_mp.insert(tp, t) =~= u.prc_mp);
            assert(labeled_step(StepLabel::KillProcessTableHidden, u, u, c));
        }
    } else if st == (KillStage::Reclaim { flushed: true }) && !kill_unowned(u, c) {
        kill_unown_enabled(u, c);
    } else if st == (KillStage::Reclaim { flushed: true }) && t.it is Some && !iommu_table_4k_empty(t.it->Some_0) {
        reveal(kill_process_iommu_leaf_step);
        let it = t.it->Some_0;
        let m = it.mapping_4k;
        vaddr_set_member_implies_least_member_exists(m.dom(), choose|x: VAddr| m.dom().contains(x));
        let iova = choose|iova: VAddr| m.dom().contains(iova) && forall|other: VAddr| #[trigger] m.dom().contains(other) ==> iova <= other;
        let kept = m.dom().remove(iova);
        let u2 = KernelU { prc_mp: u.prc_mp.insert(tp, ProcessU { it: Some(PageTableU { mapping_4k: m.restrict(kept), ..it }), ..t }), ..u };
        assert(m.restrict(kept).dom() =~= kept);
        assert(m.dom().difference(kept) =~= set![iova]);
        assert(labeled_step(StepLabel::KillProcessIommuLeaf, u, u2, c));
    } else if st == (KillStage::Quota { returned: PageSize::SZ1g }) {
        reveal(kill_process_unlock_table_step);
        let u2 = KernelU {
            prc_mp: u.prc_mp.insert(tp, ProcessU {
                pt: Some(PageTableU { lock_state: LockStateU::Unlocked, ..t.pt->Some_0 }),
                it: match t.it { Some(x) => Some(PageTableU { lock_state: LockStateU::Unlocked, ..x }), None => None },
                ..t
            }),
            thrd_mp: kill_moved(u, c, tp, KillStage::TablesEmptied),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessUnlockTable, u, u2, c));
    } else {
        reveal(kill_process_return_quota_step);
        assert(kill_process_quota_stage_after(st) is Some);
        let size = kill_process_quota_stage_after(st)->Some_0->Quota_returned;
        assert(labeled_step(StepLabel::KillProcessQuota, u, kill_quota_witness(u, c, size), c));
    }
}

/// A reclaimed target becomes a zombie, and a zombie is retired: to its parent, or, the parentless root process of a
/// container kill's target, out of the target container.
proof fn kill_zombie_implies_enabled(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), kill_world_inv(u), in_kill(u, c), kill_holds(u, c), kill_wanted_free(u, c), kill_process_target(u, c) != kill_own(u, c),
        kill_process_stage(u, c) is TablesEmptied || kill_process_stage(u, c) is Retire, kill_process_middle_step_pre(u, c), kill_walking(u, c),
    ensures kill_enabled(u, c),
{
    reveal(kernel_u_process_ownership_wf);
    assert(kill_walk_holds(u, c));
    let tp = kill_process_target(u, c);
    let t = u.prc_mp[tp];
    let ctn = t.owning_ctn;
    let container = u.ctn_mp[ctn];
    assert(u.ctn_mp.dom().contains(ctn));
    if kill_process_stage(u, c) is TablesEmptied {
        reveal(kill_process_zombify_step);
        let u2 = KernelU {
            ctn_mp: u.ctn_mp.insert(ctn, ContainerU { free_pcids: if process_sole_live_pcid_holder(u, tp) { container.free_pcids.push(t.pcid) } else { container.free_pcids }, ..container }),
            prc_mp: u.prc_mp.insert(tp, ProcessU { zombie: true, pt: None, it: None, ..t }),
            thrd_mp: kill_moved(u, c, tp, KillStage::Retire),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessZombify, u, u2, c));
    } else if t.parent is Some {
        reveal(kill_process_retire_step); reveal(kill_process_middle_step_pre);
        proc_wf_at_of(u, tp);
        let killer_prc_ptr = u.cpu_arr[c as int].current_prc->Some_0;
        let kp = u.prc_mp[killer_prc_ptr];
        let to_killer_process = u.thrd_mp[kill_killer(u, c)].syscall_progress->Some_0 is KillProcess && t.owning_ctn == kp.owning_ctn;
        assert(container.quota_4k < usize::MAX) by { reveal(kernel_u_container_quota_room_wf); };
        assert(kp.quota_4k < usize::MAX) by { reveal(kernel_u_process_quota_room_wf); };
        let parent_ptr = t.parent->Some_0;
        let quota_4k = if to_killer_process { (kp.quota_4k + 1) as usize } else { (container.quota_4k + 1) as usize };
        let u2 = KernelU {
            ctn_mp: u.ctn_mp.insert(ctn, ContainerU { owned_prcs: container.owned_prcs.remove(tp), quota_4k: if to_killer_process { container.quota_4k } else { quota_4k }, ..container }),
            prc_mp: Map::new(u.prc_mp.dom().remove(tp), |p: RwLockProcessPtr| {
                let process = if to_killer_process && p == killer_prc_ptr { ProcessU { quota_4k, ..u.prc_mp[p] } } else { u.prc_mp[p] };
                if t.uppertree_seq.contains(p) {
                    ProcessU { children: if p == parent_ptr { process.children.remove_value(tp) } else { process.children }, subtree_set: process.subtree_set.remove(tp), ..process }
                } else { process }
            }),
            thrd_mp: kill_moved(u, c, parent_ptr, KillStage::Walk),
            ..u
        };
        assert(labeled_step(StepLabel::KillProcessRetire, u, u2, c));
    } else {
        proc_wf_at_of(u, tp);
        assert(kill_ctn(u, c)) by { if !kill_ctn(u, c) { assert(t.uppertree_seq.contains(kill_own(u, c))); } };
        reveal(kill_container_retire_root_step);
        assert(kc_holds(u, c));
        kc_holds_implies_step_pre(u, c);
        let tc = kc_target(u, c);
        assert(ctn == tc);
        assert(container.quota_4k < usize::MAX) by { reveal(kernel_u_container_quota_room_wf); };
        let quota_4k = (container.quota_4k + 1) as usize;
        let u2 = KernelU {
            ctn_mp: u.ctn_mp.insert(tc, ContainerU { zombie: false, owned_prcs: container.owned_prcs.remove(tp), quota_4k, ..container }),
            prc_mp: u.prc_mp.remove(tp),
            thrd_mp: u.thrd_mp.insert(kill_killer(u, c), kill_container_killer_at(u, c, tc, ContainerKillStage::Walk)),
            ..u
        };
        assert(labeled_step(StepLabel::KillContainerRetireRoot, u, u2, c));
    }
}

/// Property (a) for `kill_process` and `kill_container`, never blocked on free locks: under the world's kill invariants and
/// restrictions, a cpu inside a kill whose wanted locks are free has an enabled kill step.
pub proof fn kill_world_inv_wanted_free_implies_kill_enabled(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), kernel_u_kill_container_facts(u), kill_world_inv(u), victim_cpus_held(u), kc_allowed(u), in_kill(u, c), kill_wanted_free(u, c),
    ensures kill_enabled(u, c),
{
    kill_holds_at(u, c);
    if !kill_walking(u, c) { kc_container_stage_implies_enabled(u, c); }
    else if kill_process_target(u, c) == kill_own(u, c) { kill_own_implies_finish_enabled(u, c); }
    else {
        kill_holds_implies_step_pre(u, c);
        let st = kill_process_stage(u, c);
        if st is Walk { kill_walk_implies_enabled(u, c); }
        else if st is Thread { kill_thread_implies_enabled(u, c); }
        else if kill_stage_reclaiming(st) { kill_reclaim_implies_enabled(u, c); }
        else { kill_zombie_implies_enabled(u, c); }
    }
}
} // verus!
