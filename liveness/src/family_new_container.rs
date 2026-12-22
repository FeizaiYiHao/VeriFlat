//! `new_container` and `new_container_with_endpoint` (design §3.8, family 8). The enter step write-locks the cpu, the
//! running container and its cpu set, the process, the thread, and the optional endpoint, read-locks the process's page
//! table, and write-locks its existing 2M windows over the range; the publish step creates the child container with its
//! root process, whose page table it write-holds, moves the recorded Off transfer cpu into it, and releases the cpu set;
//! leaf and directory steps (`Share4kLeaf`, `Share4kDirectory` with origin `NewContainer`) share the range into the root
//! process; and the finish step creates the root process's first thread and unlocks everything. A call records at most
//! `4 * len + 3` steps.
//!
//! Its labels are world labels and `new_container_locks_held` is part of `world_base_inv`. Other cpus keep its holds: the
//! frames keep a cpu-set write hold of another cpu (`foreign_holds_kept`, `object_locks_same`, `kill_d_frame`; the flush
//! steps are guarded since 35127346) and every container with its root process and parent (`containers_kept` in
//! `kill_frame` and `kill_d_frame`). The publish step needs the recorded transfer cpu to be an unlocked Off cpu of the
//! container: `new_container_holds_at` keeps it an Off cpu of the container until publishing, since another cpu moves an
//! Off cpu only while its container's cpu set is unlocked (`off_cpus_frame`), and the world invariant keeps every Off cpu
//! unlocked (`off_cpus_unlocked`; G35, closed). A cpu inside is in `in_world`.
use vstd::prelude::*;
use crate::*;
use crate::frame::*;
use crate::run_queue::*;
use crate::pagetable_locks::*;
use crate::sharer_tables::*;
use crate::fill_quota::*;
use crate::family_kill::*;
use crate::kill_frame::*;
use crate::kill_steps::*;
use crate::family_new_thread::*;
use crate::family_new_process::*;
use crate::family_exit::*;
use crate::family_map_2m::*;
use crate::family_iommu::*;
use veriflat_map_4k::*;
use veriflat_map_4k::map_4k::share_mapping_4k_spec::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;

verus! {
/// The labels of `new_container` itself; its share steps are the `Share4kLeaf` and `Share4kDirectory` labels of a cpu
/// whose recorded origin is `NewContainer`.
pub open spec fn new_container_label(l: StepLabel) -> bool { l is NewContainerEnter || l is NewContainerPublish || l is NewContainerFinish }

/// `c` is inside container creation: its cpu is write-locked and its running thread records the creation or a share into
/// the child container.
pub open spec fn in_new_container(u: KernelU, c: CpuId) -> bool {
    table_sharer(u, c) && (table_progress(u, c) is NewContainer || table_progress(u, c) is Share4k && table_progress(u, c)->Share4k_origin is NewContainer)
}

/// The creation record of `c`, before and after publishing.
pub open spec fn container_record(u: KernelU, c: CpuId) -> NewContainerProgress {
    let prog = table_progress(u, c);
    if prog is NewContainer { prog->NewContainer_0 } else { prog->Share4k_origin->NewContainer_0 }
}

/// What `c` inside container creation holds besides the page tables: its running thread, its container and process, and the
/// endpoint of a recorded descriptor; before publishing the container's cpu set and quota for publishing; after publishing
/// the child container, a child of its container, and that container's root process, empty, of the child container,
/// with share ranges equal to the recorded range and quota for the root process's thread.
pub open spec fn new_container_holds_at(u: KernelU, c: CpuId) -> bool {
    let t = cur_thread(u, c);
    let prog = table_progress(u, c);
    let rec = container_record(u, c);
    let ep_idx = rec.edp_idx;
    let ep_ptr = t.edp_descriptors[ep_idx->Some_0 as int]->Some_0;
    let ctn = t.owning_ctn;
    let cc = rec.child_ctn->Some_0;
    let root = u.ctn_mp[cc].root_prc;
    &&& t.lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.ctn_mp.dom().contains(ctn) && u.ctn_mp[ctn].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.prc_mp.dom().contains(t.owning_prc) && u.prc_mp[t.owning_prc].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& ep_idx is Some ==> edp_idx_valid(ep_idx->Some_0) && t.edp_descriptors[ep_idx->Some_0 as int] is Some
        && u.edp_mp[ep_ptr].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& prog is NewContainer ==> {
        &&& u.ctn_mp[ctn].cpu_set_lock == (LockStateU::WriteLocked { writer: c })
        &&& rec.prc_quota <= rec.funding && t.quota_4k >= 8 + rec.funding + 1 && t.quota_2m >= 2
        &&& index_valid(NUM_CPUS, rec.transfer_cpu_id) && u.cpu_arr[rec.transfer_cpu_id as int].state is Off
        &&& u.cpu_arr[rec.transfer_cpu_id as int].owning_ctn == ctn
    }
    &&& prog is Share4k ==> {
        &&& rec.child_ctn is Some && u.ctn_mp.dom().contains(cc)
        &&& u.ctn_mp[cc].lock_state == (LockStateU::WriteLocked { writer: c }) && u.ctn_mp[cc].parent == Some(ctn)
        &&& u.prc_mp.dom().contains(root) && u.prc_mp[root].lock_state == (LockStateU::WriteLocked { writer: c })
        &&& u.prc_mp[root].owning_ctn == cc && u.prc_mp[root].owned_thrds.len() == 0 && !u.prc_mp[root].zombie
        &&& prog->Share4k_source_range == rec.range && prog->Share4k_target_range == rec.range && prog->Share4k_shared <= rec.range.len
        &&& t.quota_4k >= 1
    }
}

/// Some step of `c` inside container creation is enabled: publishing, given fresh pointers for the child container and its
/// root process and the quota the publish step takes, sharing the next page, or finishing, given a fresh thread.
pub open spec fn new_container_next_pre(u: KernelU, c: CpuId) -> bool {
    let t = cur_thread(u, c);
    let rec = container_record(u, c);
    ||| new_container_publish_step_pre(u, c) && t.quota_4k >= 8 + rec.funding && t.quota_2m >= 2 && rec.prc_quota <= rec.funding
    ||| share_4k_leaf_step_pre(u, c)
    ||| new_container_exit_step_pre(u, c) && t.quota_4k > 0
}

/// Never blocked inside container creation: a cpu inside that holds what `new_container_holds_at` says and its tables
/// (`sharer_holds_tables`, `sharer_vas`), where every Off cpu is unlocked, has the publish step enabled before publishing
/// (its recorded transfer cpu is an Off cpu of its container, hence unlocked), the leaf step while pages remain, and the
/// finish step once every page is shared.
pub proof fn new_container_holds_implies_next_pre(u: KernelU, c: CpuId)
    requires
        kernel_u_ownership_wf(u), in_new_container(u, c), new_container_holds_at(u, c), sharer_holds_tables(u, c), sharer_vas(u, c),
        off_cpus_unlocked(u),
    ensures new_container_next_pre(u, c),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    let tp = u.cpu_arr[c as int].current_thrd->Some_0;
    assert(u.thrd_mp.dom().contains(tp));
    let prog = table_progress(u, c);
    let rec = container_record(u, c);
    if prog is NewContainer {
        reveal(new_container_publish_step_pre);
        assert(u.cpu_arr[rec.transfer_cpu_id as int].lock_state is Unlocked);
    } else if prog->Share4k_shared < rec.range.len {
        reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_pre_at); reveal(share_4k_locked);
        assert(table_mapping(u, c).dom().contains(rec.range.view()[prog->Share4k_shared as int]));
    } else {
        reveal(new_container_exit_step_pre);
    }
}

/// `c` inside container creation holds what `new_container_holds_at` says.
pub open spec fn new_container_holds(u: KernelU, c: CpuId) -> bool { in_new_container(u, c) ==> new_container_holds_at(u, c) }

/// Every cpu inside container creation holds its locks.
pub open spec fn new_container_locks_held(u: KernelU) -> bool { forall|x: CpuId| #![trigger table_sharer(u, x)] table_sharer(u, x) ==> new_container_holds(u, x) }

/// A step of the family: one of its own labels, or a share step of a cpu inside container creation.
pub open spec fn new_container_step(u: KernelU, l: StepLabel, d: CpuId) -> bool {
    new_container_label(l) || (l is Share4kDirectory || l is Share4kLeaf) && in_new_container(u, d)
}

/// A container-creation step of `d` keeps every other cpu that is write-locked before or after; `d` is outside or inside
/// container creation before and after.
pub proof fn new_container_step_implies_others_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), threads_wf(u), new_container_locks_held(u), new_container_step(u, l, d), labeled_step(l, u, u2, d),
    ensures
        others_kept(u, u2, d), others_slices_same(u, u2, d), op_in_step_kept(u, u2, d),
        cpu_outside(u, d) || in_new_container(u, d), cpu_outside(u2, d) || in_new_container(u2, d), !(cpu_outside(u, d) && cpu_outside(u2, d)),
        !table_op(u, d), !table_op(u2, d), !table_killer(u, d), !table_killer(u2, d), !sharer_downgrades(u, d), !sharer_downgrades(u2, d),
        !in_new_endpoint(u2, d), !in_new_thread(u2, d), !in_new_process(u2, d), !in_exit(u2, d), !in_kill(u, d), !in_kill(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    let ud = u.cpu_arr[d as int];
    match l {
        StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index } => {
            reveal(new_container_enter_step_pre); reveal(new_container_enter_step);
        },
        StepLabel::NewContainerPublish => {
            reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        StepLabel::NewContainerFinish => {
            reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        StepLabel::Share4kDirectory => {
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
        },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at); },
        _ => {},
    }
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && x != d
        && (u.cpu_arr[x as int].lock_state is WriteLocked || u2.cpu_arr[x as int].lock_state is WriteLocked)
        implies u2.cpu_arr[x as int] == u.cpu_arr[x as int] && (u.cpu_arr[x as int].current_thrd is Some ==> cur_thread(u2, x) == cur_thread(u, x)) by {
        let ux = u.cpu_arr[x as int];
        if ux.current_thrd is Some && ux.current_thrd == ud.current_thrd { assert(u.thrd_mp[ux.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: x })); }
    };
    assert forall|x: CpuId| #![trigger cpu_kept(u, u2, x)] index_valid(NUM_CPUS, x) && x != d implies cpu_kept(u, u2, x) by {
        if u.cpu_arr[x as int].lock_state is WriteLocked || u2.cpu_arr[x as int].lock_state is WriteLocked { assert(u2.cpu_arr[x as int] == u.cpu_arr[x as int]); }
    };
}

/// `new_container_step_implies_frame` for the labels `NewContainerEnter`, `NewContainerPublish`, `NewContainerFinish`.
proof fn new_container_enter_to_finish_steps_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is NewContainerEnter || l is NewContainerPublish || l is NewContainerFinish,
        kernel_u_ownership_wf(u), threads_wf(u), new_container_locks_held(u), new_container_step(u, l, d), labeled_step(l, u, u2, d),
    ensures foreign_holds_kept(u, u2, d), in_new_container(u2, d) ==> new_container_holds_at(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    new_container_step_implies_others_kept(u, u2, l, d);
    match l {
        StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index } => {
            reveal(new_container_enter_step_pre); reveal(new_container_enter_step);
        },
        StepLabel::NewContainerPublish => {
            reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        StepLabel::NewContainerFinish => {
            reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        _ => {},
    }
}

/// `new_container_step_implies_frame` for the labels `Share4kDirectory`, `Share4kLeaf`.
proof fn share_4k_directory_to_leaf_steps_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kDirectory || l is Share4kLeaf,
        kernel_u_ownership_wf(u), threads_wf(u), new_container_locks_held(u), new_container_step(u, l, d), labeled_step(l, u, u2, d),
    ensures foreign_holds_kept(u, u2, d), in_new_container(u2, d) ==> new_container_holds_at(u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    new_container_step_implies_others_kept(u, u2, l, d);
    match l {
        StepLabel::Share4kDirectory => {
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        StepLabel::Share4kLeaf => {
            reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        _ => {},
    }
}

/// A container-creation step of `d` gives up no foreign hold, and after it `d` holds what it needs inside.
pub proof fn new_container_step_implies_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), threads_wf(u), new_container_locks_held(u), new_container_step(u, l, d), labeled_step(l, u, u2, d),
    ensures foreign_holds_kept(u, u2, d), in_new_container(u2, d) ==> new_container_holds_at(u2, d),
{
    if l is NewContainerEnter || l is NewContainerPublish || l is NewContainerFinish {
        new_container_enter_to_finish_steps_implies_frame(u, u2, l, d);
    } else {
        share_4k_directory_to_leaf_steps_implies_frame(u, u2, l, d);
    }
}

/// A step that keeps every other write-locked cpu, every foreign hold, every empty process another cpu holds, and every
/// container with its root process and parent keeps `new_container_locks_held`, given the holds of `d` after it.
pub proof fn frame_implies_new_container_locks_held_kept(u: KernelU, u2: KernelU, d: CpuId)
    requires
        kernel_u_ownership_wf(u), new_container_locks_held(u), others_kept(u, u2, d), foreign_holds_kept(u, u2, d), empty_held_procs_kept(u, u2, d),
        containers_kept(u, u2, d), off_cpus_frame(u, u2, d), in_new_container(u2, d) ==> new_container_holds_at(u2, d),
    ensures new_container_locks_held(u2),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_thread_ownership_wf); reveal(kernel_u_endpoint_ownership_wf);
    assert forall|x: CpuId| #![trigger table_sharer(u2, x)] table_sharer(u2, x) implies new_container_holds(u2, x) by {
        if x != d && in_new_container(u2, x) {
            assert(cpu_kept(u, u2, x));
            let tx = u.cpu_arr[x as int].current_thrd->Some_0;
            assert(u.thrd_mp.dom().contains(tx));
            assert(cur_thread(u2, x) == cur_thread(u, x));
            assert(table_sharer(u, x) && in_new_container(u, x));
            assert(new_container_holds(u, x));
            let t = cur_thread(u, x);
            let rec = container_record(u, x);
            assert(u2.ctn_mp.dom().contains(t.owning_ctn));
            if rec.edp_idx is Some {
                let ep_ptr = t.edp_descriptors[rec.edp_idx->Some_0 as int]->Some_0;
                assert(u.thrd_mp[tx].edp_descriptors[rec.edp_idx->Some_0 as int] is Some);
                assert(u.edp_mp.dom().contains(ep_ptr));
                assert(u2.edp_mp[ep_ptr].lock_state == u.edp_mp[ep_ptr].lock_state);
            }
            if table_progress(u, x) is NewContainer {
                let y = rec.transfer_cpu_id;
                assert(u2.cpu_arr[y as int] == u2.cpu_arr[y as int]);
                if in_new_container(u, d) && table_progress(u, d) is NewContainer && container_record(u, d).transfer_cpu_id == y {
                    assert(table_sharer(u, d) && new_container_holds(u, d));
                    assert(cur_thread(u, d).owning_ctn == t.owning_ctn);
                }
            }
            if table_progress(u, x) is Share4k {
                let cc = rec.child_ctn->Some_0;
                let root = u.ctn_mp[cc].root_prc;
                assert(u2.ctn_mp[cc].root_prc == root);
                assert(proc_kview(u2.prc_mp[root]) == proc_kview(u.prc_mp[root]));
            }
        }
    };
}

/// `new_container_step_implies_kill_frame` for the labels `NewContainerEnter`, `NewContainerPublish`, `NewContainerFinish`.
proof fn new_container_enter_to_finish_steps_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is NewContainerEnter || l is NewContainerPublish || l is NewContainerFinish,
        kernel_u_ownership_wf(u), kill_world_inv(u), new_container_locks_held(u), new_container_step(u, l, d), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_process_ownership_wf);
    new_container_step_implies_others_kept(u, u2, l, d);
    match l {
        StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index } => {
            reveal(new_container_enter_step_pre); reveal(new_container_enter_step);
        },
        StepLabel::NewContainerPublish => {
            reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created);
            assert(table_sharer(u, d) && new_container_holds(u, d));
            let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
            let child = u2.ctn_mp[thread.owning_ctn].children.last();
            let root = u2.ctn_mp[child].root_prc;
            assert(proc_wf_at(u2, root));
            assert(proc_new_ok(u2, d, root));
            assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u2.prc_mp.dom().contains(p) && !u.prc_mp.dom().contains(p)
                implies proc_new_ok(u2, d, p) by { assert(p == root); };
        },
        StepLabel::NewContainerFinish => {
            reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed);
            assert(table_sharer(u, d) && new_container_holds(u, d));
            let root = sharer_child(u, d)->Some_0;
            let s = u.prc_mp[root].owned_thrds;
            let n = u2.prc_mp[root].owned_thrds.last();
            assert(u2.prc_mp[root].owned_thrds == s.push(n) && !u.thrd_mp.dom().contains(n));
            assert(s.len() == 0);
            assert(s.push(n).no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < s.push(n).len() && 0 <= j < s.push(n).len() && i != j implies s.push(n)[i] != s.push(n)[j] by {};
            };
            assert forall|t: RwLockThreadPtr| #![trigger u2.prc_mp[root].owned_thrds.contains(t)] u2.prc_mp[root].owned_thrds.contains(t)
                implies s.contains(t) || !u.thrd_mp.dom().contains(t) && u2.thrd_mp.dom().contains(t) && u2.thrd_mp[t].owning_prc == root by {
                let i = choose|i: int| 0 <= i < s.push(n).len() && s.push(n)[i] == t;
            };
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {
        assert(u2.prc_mp[p].lock_state != u.prc_mp[p].lock_state ==> u.prc_mp[p].lock_state is Unlocked || u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(u2.prc_mp[p].owned_thrds != u.prc_mp[p].owned_thrds ==> u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p)
            && !u.prc_mp[p].zombie);
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) {
            assert(u2.thrd_mp[t].being_killed == u.thrd_mp[t].being_killed && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc);
            assert(u2.thrd_mp[t].state is DANGLING ==> u.thrd_mp[t].state is DANGLING);
            assert(thread_wf_at(u2.thrd_mp[t]) || thread_wf_view(u2.thrd_mp[t]) == thread_wf_view(u.thrd_mp[t]));
        }
    };
    assert(forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_arr[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_arr[x as int].op is InStep);
    assert(!cpu_outside(u2, d) && u2.cpu_arr[d as int].current_thrd is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u.prc_mp.dom().subset_of(u2.prc_mp.dom()) && u.thrd_mp.dom().subset_of(u2.thrd_mp.dom()) && u2.kernel_l4_end == u.kernel_l4_end);
    assert(containers_kept(u, u2, d));
}

/// `new_container_step_implies_kill_frame` for the labels `Share4kDirectory`, `Share4kLeaf`.
proof fn share_4k_directory_to_leaf_steps_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kDirectory || l is Share4kLeaf,
        kernel_u_ownership_wf(u), kill_world_inv(u), new_container_locks_held(u), new_container_step(u, l, d), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_process_ownership_wf);
    new_container_step_implies_others_kept(u, u2, l, d);
    match l {
        StepLabel::Share4kDirectory => {
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        StepLabel::Share4kLeaf => {
            reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
            assert(table_sharer(u, d) && new_container_holds(u, d));
        },
        _ => {},
    }
    assert forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) implies proc_kept(u, u2, d, p) by {
        assert(u2.prc_mp[p].lock_state != u.prc_mp[p].lock_state ==> u.prc_mp[p].lock_state is Unlocked || u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(u2.prc_mp[p].owned_thrds != u.prc_mp[p].owned_thrds ==> u.prc_mp[p].lock_state == (LockStateU::WriteLocked { writer: d }) && owned_grown_fresh(u, u2, p)
            && !u.prc_mp[p].zombie);
    };
    assert forall|t: RwLockThreadPtr| #![trigger u2.thrd_mp[t]] u2.thrd_mp.dom().contains(t) implies thread_kept(u, u2, d, t) by {
        if u.thrd_mp.dom().contains(t) {
            assert(u2.thrd_mp[t].being_killed == u.thrd_mp[t].being_killed && u2.thrd_mp[t].owning_prc == u.thrd_mp[t].owning_prc);
            assert(u2.thrd_mp[t].state is DANGLING ==> u.thrd_mp[t].state is DANGLING);
            assert(thread_wf_at(u2.thrd_mp[t]) || thread_wf_view(u2.thrd_mp[t]) == thread_wf_view(u.thrd_mp[t]));
        }
    };
    assert(forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] index_valid(NUM_CPUS, x) && cpu_outside(u2, x) && u2.cpu_arr[x as int].op is InStep
        ==> cpu_outside(u, x) && u.cpu_arr[x as int].op is InStep);
    assert(!cpu_outside(u2, d) && u2.cpu_arr[d as int].current_thrd is Some ==> cur_thread(u2, d).lock_state == (LockStateU::WriteLocked { writer: d })
        || !cpu_outside(u, d) && u2.cpu_arr[d as int].current_thrd == u.cpu_arr[d as int].current_thrd && cur_thread(u2, d).lock_state == cur_thread(u, d).lock_state
            && cur_thread(u, d).lock_state == (LockStateU::WriteLocked { writer: d }));
    assert(u.prc_mp.dom().subset_of(u2.prc_mp.dom()) && u.thrd_mp.dom().subset_of(u2.thrd_mp.dom()) && u2.kernel_l4_end == u.kernel_l4_end);
    assert(containers_kept(u, u2, d));
}

/// A container-creation step of `d` keeps the kill frame: it changes its own process and thread, creates the root process
/// write-held by it, and gives that process its first thread; no container disappears.
pub proof fn new_container_step_implies_kill_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), kill_world_inv(u), new_container_locks_held(u), new_container_step(u, l, d), labeled_step(l, u, u2, d),
    ensures kill_frame(u, u2, d),
{
    if l is NewContainerEnter || l is NewContainerPublish || l is NewContainerFinish {
        new_container_enter_to_finish_steps_implies_kill_frame(u, u2, l, d);
    } else {
        share_4k_directory_to_leaf_steps_implies_kill_frame(u, u2, l, d);
    }
}

/// `new_container_step_implies_table_invariants_kept` for the labels `NewContainerEnter`, `NewContainerPublish`,
/// `Share4kDirectory`.
proof fn new_container_enter_to_share_4k_directory_steps_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is NewContainerEnter || l is NewContainerPublish || l is Share4kDirectory,
        kernel_u_ownership_wf(u), threads_wf(u), new_process_locks_held(u), new_container_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u),
        fill_quota(u), fill_quota_2m(u), new_container_step(u, l, d), labeled_step(l, u, u2, d), kill_frame(u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    new_container_step_implies_others_kept(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let pd = cur_thread(u, d).owning_prc;
    match l {
        StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index } => {
            reveal(new_container_enter_step_pre); reveal(new_container_enter_step);
            sharer_enter_implies_locks_consistent_kept(u, u2, d, pd, range);
            assert(sharer_vas(u2, d));
            table_mappings_same_implies_vas_kept(u, u2, d);
            windows_grown_implies_fill_quota_kept(u, u2, d);
            windows_grown_implies_fill_quota_2m_kept(u, u2, d);
        },
        StepLabel::NewContainerPublish => {
            reveal(new_container_publish_step_pre); reveal(new_container_publish_step); reveal(kernel_u_container_root_created);
            assert(table_sharer(u, d) && new_container_holds(u, d) && sharer_holds_tables(u, d));
            let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
            let child = u2.ctn_mp[thread.owning_ctn].children.last();
            let root = u2.ctn_mp[child].root_prc;
            sharer_publish_implies_locks_consistent_kept(u, u2, d, root);
            sharer_publish_implies_vas_kept(u, u2, d, root);
            windows_grown_implies_fill_quota_kept(u, u2, d);
            windows_grown_implies_fill_quota_2m_kept(u, u2, d);
        },
        StepLabel::Share4kDirectory => {
            reveal(share_4k_directory_step_pre); reveal(share_4k_directory_step); reveal(share_4k_directory_at); reveal(share_4k_directory_pre_at);
            assert(table_sharer(u, d) && new_container_holds(u, d) && sharer_holds_tables(u, d) && sharer_vas(u, d));
            let ch = sharer_child(u, d)->Some_0;
            let old_w = table_windows(u, ch);
            let new_w = table_windows(u2, ch);
            if cur_thread(u2, d).syscall_progress->Some_0->Share4k_directory is L3 {
                assert(!new_w.dom().subset_of(old_w.dom()));
                let w0 = choose|w0: WindowVa| new_w.dom().contains(w0) && !old_w.dom().contains(w0);
                assert(new_w == pagetable_window_locks_after_new_l2_page(old_w, spec_v2l4index(w0.va), spec_v2l3index(w0.va), table_range(u, d), d));
            }
            assert(old_w.dom().subset_of(new_w.dom()));
            assert forall|p: RwLockProcessPtr| #![trigger table_present(u2, p)] table_present(u2, p) == table_present(u, p)
                && (table_present(u, p) ==> table_lock(u2, p) == table_lock(u, p) && table_windows(u, p).dom().subset_of(table_windows(u2, p).dom())) by {};
            assert forall|p: RwLockProcessPtr, w: WindowVa| #![trigger table_windows(u2, p).dom().contains(w)]
                table_present(u2, p) && table_windows(u2, p).dom().contains(w) implies window_kept_or_new(u, u2, d, p, w) by {};
            table_frame_implies_locks_consistent_kept(u, u2, d);
            assert(sharer_vas(u2, d)) by {
                assert(table_progress(u2, d)->Share4k_origin == table_progress(u, d)->Share4k_origin);
                assert(table_progress(u2, d)->Share4k_shared == table_progress(u, d)->Share4k_shared);
                assert(table_range(u2, d) == table_range(u, d) && sharer_target_range(u2, d) == sharer_target_range(u, d));
                assert(sharer_child(u2, d) == sharer_child(u, d) && table_proc(u2, d) == pd);
                assert(table_maps(u2, pd) == table_maps(u, pd) && table_maps(u2, ch) == table_maps(u, ch));
            };
            table_mappings_same_implies_vas_kept(u, u2, d);
            windows_grown_implies_fill_quota_kept(u, u2, d);
            windows_grown_implies_fill_quota_2m_kept(u, u2, d);
        },
        _ => {},
    }
}

/// `new_container_step_implies_table_invariants_kept` for the labels `Share4kLeaf`, `NewContainerFinish`.
proof fn share_4k_leaf_to_new_container_finish_steps_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires l is Share4kLeaf || l is NewContainerFinish,
        kernel_u_ownership_wf(u), threads_wf(u), new_process_locks_held(u), new_container_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u),
        fill_quota(u), fill_quota_2m(u), new_container_step(u, l, d), labeled_step(l, u, u2, d), kill_frame(u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    reveal(kernel_u_cpu_ownership_wf);
    new_container_step_implies_others_kept(u, u2, l, d);
    kill_frames_implies_holder_refs_kept(u, u2, d);
    cpus_and_refs_kept_implies_others_unchanged(u, u2, d);
    let pd = cur_thread(u, d).owning_prc;
    match l {
        StepLabel::Share4kLeaf => {
            reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_step); reveal(share_4k_leaf_at); reveal(share_4k_leaf_pre_at);
            assert(table_sharer(u, d) && new_container_holds(u, d) && sharer_holds_tables(u, d));
            table_views_same_implies_locks_consistent_kept(u, u2, d);
            sharer_leaf_implies_vas_kept(u, u2, d);
            windows_grown_implies_fill_quota_kept(u, u2, d);
            windows_grown_implies_fill_quota_2m_kept(u, u2, d);
        },
        StepLabel::NewContainerFinish => {
            reveal(new_container_exit_step_pre); reveal(new_container_exit_step); reveal(kernel_u_new_thread_changed);
            assert(table_sharer(u, d) && new_container_holds(u, d) && sharer_holds_tables(u, d));
            let ch = sharer_child(u, d)->Some_0;
            sharer_finish_implies_locks_consistent_kept(u, u2, d, pd, ch);
            table_mappings_same_implies_vas_kept(u, u2, d);
            windows_grown_implies_fill_quota_kept(u, u2, d);
            windows_grown_implies_fill_quota_2m_kept(u, u2, d);
        },
        _ => {},
    }
}

/// Every container-creation step keeps pagetable lock consistency, VA progress, both fill quotas, and every IOMMU table.
pub proof fn new_container_step_implies_table_invariants_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires
        kernel_u_ownership_wf(u), threads_wf(u), new_process_locks_held(u), new_container_locks_held(u), pagetable_locks_consistent(u), table_ops_vas(u),
        fill_quota(u), fill_quota_2m(u), new_container_step(u, l, d), labeled_step(l, u, u2, d), kill_frame(u, u2, d),
    ensures pagetable_locks_consistent(u2), table_ops_vas(u2), fill_quota(u2), fill_quota_2m(u2), iommu_tables_kept(u, u2, d),
{
    if l is NewContainerEnter || l is NewContainerPublish || l is Share4kDirectory {
        new_container_enter_to_share_4k_directory_steps_implies_table_invariants_kept(u, u2, l, d);
    } else {
        share_4k_leaf_to_new_container_finish_steps_implies_table_invariants_kept(u, u2, l, d);
    }
}

/// One call with its arguments.
pub ghost struct NewContainerCall {
    pub va: VAddr, pub len: usize, pub funding: usize, pub process_quota: usize, pub transfer_cpu: CpuId, pub regs: Registers, pub uses_fp: bool, pub ep_idx: Option<EndpointIdx>,
}

/// `t` is a complete trace of `call` on `c` as its exec contract ensures it on success, or nothing.
pub open spec fn new_container_call_trace_ok(call: NewContainerCall, t: Seq<KernelStep>, c: CpuId) -> bool {
    t.len() == 0
        || new_container_commit_trace(t, t[0].old_u, c, spec_va_range_4k(call.va, call.len), call.funding, call.process_quota, call.transfer_cpu, call.regs, call.uses_fp, call.ep_idx)
}

/// Enter, publish, one leaf and up to three directories per page, and finish.
pub open spec fn new_container_call_bound(call: NewContainerCall) -> nat { 4 * call.len as nat + 3 }

pub proof fn new_container_call_trace_ok_implies_len_bounded(call: NewContainerCall, t: Seq<KernelStep>, c: CpuId)
    requires new_container_call_trace_ok(call, t, c),
    ensures t.len() <= new_container_call_bound(call),
{ reveal(new_container_commit_trace); }
} // verus!
