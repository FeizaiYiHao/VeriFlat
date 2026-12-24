use vstd::prelude::*;
use crate::*;
use veriflat_map_4k::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_new_thread::syscall_new_endpoint::syscall_new_endpoint_spec::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::syscall_alloc_quota_spec::*;

verus! {
/// The running thread of cpu `c`.
pub open spec fn cur_thread(u: KernelU, c: CpuId) -> ThreadU { u.thrd_mp[u.cpu_arr[c as int].current_thrd->Some_0] }

/// What a step of another cpu must leave alone for `c`: its cpu entry and its running thread.
pub open spec fn cpu_slice(u: KernelU, c: CpuId) -> (CpuU, ThreadU) { (u.cpu_arr[c as int], cur_thread(u, c)) }

/// `c` is inside endpoint creation: its cpu is write-locked and its running thread records `NewEndpoint` progress.
pub open spec fn in_new_endpoint(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some
    &&& cur_thread(u, c).syscall_progress->Some_0 is NewEndpoint
}

/// `c` is inside a 4K mapping: its cpu is write-locked and its running thread records `Mmap4k` progress, or records none
/// and is write-locked since the hold step.
pub open spec fn in_mmap_4k(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state is WriteLocked
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is Some ==> cur_thread(u, c).syscall_progress->Some_0 is Mmap4k
    &&& cur_thread(u, c).syscall_progress is None ==> cur_thread(u, c).lock_state == (LockStateU::WriteLocked { writer: c })
        && u.cpu_arr[c as int].lock_state == (LockStateU::WriteLocked { writer: c })
}

/// `c` holds its cpu and nothing of its running thread, which records no progress: between the container lock step of
/// `new_endpoint` or `alloc_quota_4k` and the call's next step, and between the finish step of endpoint creation and the
/// release step. That it holds its container too is `cpu_and_container_held`, which `container_holder` carries.
pub open spec fn in_container_hold(u: KernelU, c: CpuId) -> bool {
    &&& index_valid(NUM_CPUS, c)
    &&& u.cpu_arr[c as int].lock_state == (LockStateU::WriteLocked { writer: c })
    &&& u.cpu_arr[c as int].current_thrd is Some
    &&& cur_thread(u, c).syscall_progress is None
    &&& cur_thread(u, c).lock_state != (LockStateU::WriteLocked { writer: c })
}

/// `c` is inside a pilot syscall: endpoint creation, a 4K mapping, or the held cpu and container of `new_endpoint` and
/// `alloc_quota_4k`.
pub open spec fn in_pilot(u: KernelU, c: CpuId) -> bool { in_new_endpoint(u, c) || in_mmap_4k(u, c) || in_container_hold(u, c) }

/// Remaining work of `c` inside a pilot syscall: every 4K mapping step but downgrading and entering to fill consumes one
/// 4K quota of the thread, so the thread's quota plus one for a pending downgrade and two for a pending fill entry bounds
/// the steps before the exit step. Endpoint creation consumes one 4K quota of the thread at its finish step, and U lets a
/// cpu that holds its cpu and container enter it again, so twice the quota bounds the steps inside endpoint creation and
/// one more those from the held cpu and container.
pub open spec fn pilot_measure(u: KernelU, c: CpuId) -> nat {
    let t = cur_thread(u, c);
    if in_new_endpoint(u, c) { 2 * t.quota_4k as nat }
    else if in_container_hold(u, c) { 2 * t.quota_4k as nat + 1 }
    else if !in_mmap_4k(u, c) { 0 }
    else if t.syscall_progress is None { t.quota_4k as nat + 2 }
    else if t.syscall_progress->Some_0->Mmap4k_phase is Fill { t.quota_4k as nat + 1 }
    else { t.quota_4k as nat }
}

/// Some step of `c` inside a pilot syscall is enabled: finishing endpoint creation, releasing the held cpu and container,
/// or a release, directory, downgrade, leaf, or exit step of a 4K mapping.
pub open spec fn pilot_next_pre(u: KernelU, c: CpuId) -> bool {
    ||| new_endpoint_exit_step_pre(u, c) || container_release_step_pre(u, c) || mmap_release_step_pre(u, c) || mmap_4k_directory_step_pre(u, c)
    ||| mmap_4k_downgrade_step_pre(u, c) || mmap_4k_leaf_step_pre(u, c) || mmap_4k_exit_step_pre(u, c)
}

/// `c` is inside a pilot syscall and a step of it is enabled.
pub open spec fn pilot_enabled(c: CpuId) -> spec_fn(KernelU) -> bool { |u: KernelU| in_pilot(u, c) && pilot_next_pre(u, c) }

/// Cpu `w` can write-lock its container.
pub open spec fn lock_enabled(w: CpuId) -> spec_fn(KernelU) -> bool { |u: KernelU| container_lock_step_pre(u, w) }

/// The container lock step.
pub open spec fn lock_taken() -> spec_fn(StepLabel) -> bool { |l: StepLabel| l is ContainerLock }

/// Container `ctn` is unlocked and has no concrete lock owner.
pub open spec fn container_unlocked(u: KernelU, ctn: RwLockContainerPtr) -> bool {
    u.ctn_mp[ctn].lock_state is Unlocked && u.ctn_mp[ctn].write_owner is None
}

/// `alloc_quota_4k` of a process at depth `depth` in container `ctn` would return `ErrorContainerLockOrderConflict`:
/// `ctn` is write-held by a live owner below that depth.
pub open spec fn lock_order_conflict(u: KernelU, ctn: RwLockContainerPtr, depth: usize) -> bool {
    u.ctn_mp[ctn].write_owner is Some && u.ctn_mp[ctn].write_owner->Some_0 < LockOwnerId::Some(depth)
}

/// Every cpu inside endpoint creation write-holds itself, its container, its process, and its running thread, and records
/// a valid descriptor index.
pub open spec fn new_endpoint_locks_held(u: KernelU) -> bool {
    forall|x: CpuId| #![trigger u.cpu_arr[x as int]] in_new_endpoint(u, x) ==> {
        let cpu = u.cpu_arr[x as int];
        &&& cpu.lock_state == (LockStateU::WriteLocked { writer: x })
        &&& u.ctn_mp[cpu.owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
        &&& u.prc_mp[cpu.current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: x })
        &&& cur_thread(u, x).lock_state == (LockStateU::WriteLocked { writer: x })
        &&& edp_idx_valid(cur_thread(u, x).syscall_progress->Some_0->NewEndpoint_edp_idx)
    }
}

/// Cpu `x` holds its cpu and its container `ctn` under its process's depth, inside endpoint creation or with nothing of its
/// running thread held: from its container lock step to its release or quota step.
pub open spec fn container_holder(u: KernelU, x: CpuId, ctn: RwLockContainerPtr) -> bool {
    &&& cpu_and_container_held(u, x)
    &&& u.cpu_arr[x as int].owning_ctn == ctn
    &&& in_new_endpoint(u, x) || in_container_hold(u, x)
}

/// A concrete owner of container `ctn` is the cpu that write-holds it since its container lock step in its own container.
pub open spec fn container_owner_held(u: KernelU, ctn: RwLockContainerPtr) -> bool {
    let x = u.ctn_mp[ctn].lock_state->WriteLocked_writer;
    u.ctn_mp[ctn].write_owner is Some ==> u.ctn_mp[ctn].lock_state is WriteLocked && container_holder(u, x, ctn)
}

/// An own pilot step of `c`: only entering creates endpoint-creation progress, which writes the process and thread locks
/// under the held cpu and container and keeps the cpu's container and process; the entry starts from the held cpu and
/// container, to which the container lock step and the finish step lead; from endpoint creation the step is the finish
/// step; only the release and quota steps leave the held cpu and container for outside; and a step from inside a pilot
/// syscall leaves it or decreases `pilot_measure`.
pub proof fn pilot_own_step_implies_measure_decreases(u: KernelU, u2: KernelU, l: StepLabel, c: CpuId)
    requires kernel_u_ownership_wf(u), pilot_label(l), held_step_allowed(u, l, c), labeled_step(l, u, u2, c),
    ensures
        in_new_endpoint(u2, c) ==> l is NewEndpointEnter,
        l is NewEndpointEnter ==> {
            &&& in_container_hold(u, c) && cpu_and_container_held(u, c) && cpu_and_container_held(u2, c)
            &&& in_new_endpoint(u2, c)
            &&& u2.cpu_arr[c as int].owning_ctn == u.cpu_arr[c as int].owning_ctn
            &&& u2.cpu_arr[c as int].current_prc == u.cpu_arr[c as int].current_prc
            &&& cur_thread(u2, c).lock_state == (LockStateU::WriteLocked { writer: c })
            &&& edp_idx_valid(cur_thread(u2, c).syscall_progress->Some_0->NewEndpoint_edp_idx)
        },
        l is ContainerLock ==> in_container_hold(u2, c) && cpu_and_container_held(u2, c) && u2.cpu_arr[c as int].owning_ctn == u.cpu_arr[c as int].owning_ctn,
        l is NewEndpointFinish ==> in_new_endpoint(u, c) && u2.cpu_arr[c as int] == u.cpu_arr[c as int]
            && (u.cpu_arr[c as int].lock_state == (LockStateU::WriteLocked { writer: c }) ==> in_container_hold(u2, c)),
        in_pilot(u, c) ==> (in_pilot(u2, c) ==> pilot_measure(u2, c) < pilot_measure(u, c)),
        in_new_endpoint(u, c) ==> l is NewEndpointFinish,
        in_container_hold(u, c) ==> l is NewEndpointEnter || ((l is ContainerRelease || l is AllocQuota4k) && !in_pilot(u2, c)),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        _ => {},
    }
}

/// A pilot step of another cpu `d` leaves the cpu entry of `c` and, when `c` runs a thread, that thread unchanged: the two
/// running threads differ because each is RUNNING on its own cpu.
pub proof fn pilot_other_step_implies_cpu_slice_unchanged(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, c: CpuId)
    requires kernel_u_ownership_wf(u), pilot_label(l), labeled_step(l, u, u2, d), d != c, index_valid(NUM_CPUS, c),
    ensures
        u2.cpu_arr[c as int] == u.cpu_arr[c as int],
        u.cpu_arr[c as int].current_thrd is Some ==> cur_thread(u2, c) == cur_thread(u, c),
        cpu_slice(u2, c) == cpu_slice(u, c) || u.cpu_arr[c as int].current_thrd is None,
{
    reveal(kernel_u_cpu_ownership_wf);
    let uc = u.cpu_arr[c as int];
    let ud = u.cpu_arr[d as int];
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        _ => {},
    }
    if uc.current_thrd is Some && ud.current_thrd is Some && uc.current_thrd == ud.current_thrd {
        assert(u.thrd_mp[uc.current_thrd->Some_0].state == (ThreadState::RUNNING { cpu_id: c }));
    }
}

/// Container `ctn` changes its lock only when the stepping cpu `d` takes its container lock step in it, which write-locks
/// the unlocked `ctn` under the depth of `d`'s process, or its release or quota step in it, which unlocks `ctn`, held by
/// `d`, with no owner. No step changes the depth of a process or removes one.
pub proof fn pilot_step_implies_container_lock_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, ctn: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), pilot_label(l), labeled_step(l, u, u2, d),
    ensures
        ({
            let o = u.ctn_mp[ctn];
            let n = u2.ctn_mp[ctn];
            let cpu = u.cpu_arr[d as int];
            if l is ContainerLock && ctn == cpu.owning_ctn {
                o.lock_state is Unlocked && n.lock_state == (LockStateU::WriteLocked { writer: d })
                    && n.write_owner == Some(LockOwnerId::Some(u.prc_mp[cpu.current_prc->Some_0].depth))
            } else if (l is ContainerRelease || l is AllocQuota4k) && ctn == cpu.owning_ctn {
                o.lock_state == (LockStateU::WriteLocked { writer: d }) && container_unlocked(u2, ctn)
            } else { n.lock_state == o.lock_state && n.write_owner == o.write_owner }
        }),
        u2.ctn_mp.dom().contains(ctn) == u.ctn_mp.dom().contains(ctn), u2.cpu_arr.len() == u.cpu_arr.len(),
        forall|p: RwLockProcessPtr| #![trigger u2.prc_mp[p]] u.prc_mp.dom().contains(p) ==> u2.prc_mp.dom().contains(p) && u2.prc_mp[p].depth == u.prc_mp[p].depth,
{
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        _ => {},
    }
}

/// Process `prc` changes its lock only when the stepping cpu `d` enters endpoint creation from it, which write-locks it,
/// or finishes endpoint creation from it, which unlocks it.
pub proof fn pilot_step_implies_process_lock_frame(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, prc: RwLockProcessPtr)
    requires kernel_u_ownership_wf(u), pilot_label(l), labeled_step(l, u, u2, d),
    ensures ({
        let n = u2.prc_mp[prc].lock_state;
        let cpu = u.cpu_arr[d as int];
        if l is NewEndpointEnter && prc == cpu.current_prc->Some_0 { n == (LockStateU::WriteLocked { writer: d }) }
        else if l is NewEndpointFinish && prc == cpu.current_prc->Some_0 { n is Unlocked }
        else { n == u.prc_mp[prc].lock_state }
    }),
{
    match l {
        StepLabel::ContainerLock => { reveal(container_lock_step_pre); reveal(container_lock_step); },
        StepLabel::ContainerRelease => { reveal(container_release_step_pre); reveal(container_release_step); },
        StepLabel::NewEndpointEnter { slot } => { reveal(new_endpoint_enter_step_pre); reveal(new_endpoint_enter_step); },
        StepLabel::NewEndpointFinish => { reveal(new_endpoint_exit_step_pre); reveal(new_endpoint_exit_step); reveal(kernel_u_new_endpoint_changed); },
        StepLabel::AllocQuota4k { alloc_amount } => { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::Mmap4kHold { range } => { reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { range, phase } => { reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step_pre); reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step_pre); reveal(mmap_release_step); },
        _ => {},
    }
}

/// Every pilot step keeps `new_endpoint_locks_held`.
pub proof fn pilot_step_implies_new_endpoint_locks_held(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId)
    requires kernel_u_ownership_wf(u), new_endpoint_locks_held(u), pilot_label(l), held_step_allowed(u, l, d), labeled_step(l, u, u2, d),
    ensures new_endpoint_locks_held(u2),
{
    pilot_own_step_implies_measure_decreases(u, u2, l, d);
    assert forall|x: CpuId| #![trigger u2.cpu_arr[x as int]] in_new_endpoint(u2, x) implies {
        let cpu = u2.cpu_arr[x as int];
        &&& cpu.lock_state == (LockStateU::WriteLocked { writer: x })
        &&& u2.ctn_mp[cpu.owning_ctn].lock_state == (LockStateU::WriteLocked { writer: x })
        &&& u2.prc_mp[cpu.current_prc->Some_0].lock_state == (LockStateU::WriteLocked { writer: x })
        &&& cur_thread(u2, x).lock_state == (LockStateU::WriteLocked { writer: x })
        &&& edp_idx_valid(cur_thread(u2, x).syscall_progress->Some_0->NewEndpoint_edp_idx)
    } by {
        let cx = u.cpu_arr[x as int];
        let cd = u.cpu_arr[d as int];
        pilot_step_implies_container_lock_frame(u, u2, l, d, cx.owning_ctn);
        pilot_step_implies_process_lock_frame(u, u2, l, d, cx.current_prc->Some_0);
        if x != d {
            pilot_other_step_implies_cpu_slice_unchanged(u, u2, l, d, x);
            assert(in_new_endpoint(u, x));
            if l is NewEndpointEnter { reveal(new_endpoint_enter_step_pre); }
            if l is ContainerLock { reveal(container_lock_step_pre); }
            if l is NewEndpointFinish {
                reveal(new_endpoint_exit_step_pre);
                assert(in_new_endpoint(u, d) && u.cpu_arr[d as int] == cd);
            }
        }
    };
}

/// A pilot step of another cpu `d` keeps the hold of `x` on its container `ctn`.
pub proof fn pilot_other_step_implies_container_holder_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, x: CpuId, ctn: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), container_holder(u, x, ctn), pilot_label(l), labeled_step(l, u, u2, d), d != x,
    ensures container_holder(u2, x, ctn), pilot_measure(u2, x) == pilot_measure(u, x),
{
    pilot_step_implies_container_lock_frame(u, u2, l, d, ctn);
    pilot_other_step_implies_cpu_slice_unchanged(u, u2, l, d, x);
    assert(u2.prc_mp[u.cpu_arr[x as int].current_prc->Some_0].depth == u.prc_mp[u.cpu_arr[x as int].current_prc->Some_0].depth);
}

/// An own pilot step of a cpu `x` that holds its container `ctn` is its release or quota step, which leaves `ctn` unlocked
/// without owner, or keeps the hold and decreases `pilot_measure`.
pub proof fn pilot_own_step_implies_container_released_or_holder_kept(u: KernelU, u2: KernelU, l: StepLabel, x: CpuId, ctn: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), container_holder(u, x, ctn), pilot_label(l), held_step_allowed(u, l, x), labeled_step(l, u, u2, x),
    ensures
        (l is ContainerRelease || l is AllocQuota4k) && container_unlocked(u2, ctn)
            || container_holder(u2, x, ctn) && pilot_measure(u2, x) < pilot_measure(u, x),
{
    pilot_own_step_implies_measure_decreases(u, u2, l, x);
    pilot_step_implies_container_lock_frame(u, u2, l, x, ctn);
    assert(u2.prc_mp[u.cpu_arr[x as int].current_prc->Some_0].depth == u.prc_mp[u.cpu_arr[x as int].current_prc->Some_0].depth);
}

/// Every pilot step keeps `container_owner_held` for container `ctn`.
pub proof fn pilot_step_implies_container_owner_held(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, ctn: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), container_owner_held(u, ctn), pilot_label(l), held_step_allowed(u, l, d), labeled_step(l, u, u2, d),
    ensures container_owner_held(u2, ctn),
{
    pilot_own_step_implies_measure_decreases(u, u2, l, d);
    pilot_step_implies_container_lock_frame(u, u2, l, d, ctn);
    let x = u.ctn_mp[ctn].lock_state->WriteLocked_writer;
    if u2.ctn_mp[ctn].write_owner is Some && !(l is ContainerLock && ctn == u.cpu_arr[d as int].owning_ctn) {
        if x != d { pilot_other_step_implies_container_holder_kept(u, u2, l, d, x, ctn); }
        else { pilot_own_step_implies_container_released_or_holder_kept(u, u2, l, d, ctn); }
    }
}

/// A cpu that holds its container can take a step: the finish step inside endpoint creation, else the release step.
pub proof fn container_holder_implies_step_enabled(u: KernelU, x: CpuId, ctn: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), new_endpoint_locks_held(u), container_holder(u, x, ctn),
    ensures pilot_enabled(x)(u),
{
    if in_new_endpoint(u, x) { new_endpoint_locks_held_implies_finish_enabled(u, x); } else { reveal(container_release_step_pre); }
}

/// The cpu `c` inside endpoint creation can finish when `new_endpoint_locks_held` holds.
pub proof fn new_endpoint_locks_held_implies_finish_enabled(u: KernelU, c: CpuId)
    requires kernel_u_ownership_wf(u), new_endpoint_locks_held(u), in_new_endpoint(u, c),
    ensures new_endpoint_exit_step_pre(u, c), pilot_enabled(c)(u),
{
    reveal(kernel_u_cpu_ownership_wf);
    reveal(new_endpoint_exit_step_pre);
    assert(u.cpu_arr[c as int] == u.cpu_arr[c as int]);
}

/// A pilot step that is not the container lock step of a process shallower than `depth` in container `ctn` keeps `ctn`
/// free of a lock-order conflict for that depth.
pub proof fn pilot_step_implies_no_lock_order_conflict_kept(u: KernelU, u2: KernelU, l: StepLabel, d: CpuId, ctn: RwLockContainerPtr, depth: usize)
    requires
        kernel_u_ownership_wf(u), pilot_label(l), labeled_step(l, u, u2, d), !lock_order_conflict(u, ctn, depth),
        l is ContainerLock && u.cpu_arr[d as int].owning_ctn == ctn ==> u.prc_mp[u.cpu_arr[d as int].current_prc->Some_0].depth >= depth,
    ensures !lock_order_conflict(u2, ctn, depth),
{ pilot_step_implies_container_lock_frame(u, u2, l, d, ctn); }

/// Without a lock-order conflict for the depth of its process in the state `u` at entry, `alloc_quota_4k` on cpu `w` does
/// not return `ErrorContainerLockOrderConflict`, whatever state `mid` its second section starts from.
pub proof fn no_lock_order_conflict_implies_alloc_quota_4k_result_not_conflict(u: KernelU, mid: KernelU, w: CpuId, amount: usize)
    requires !lock_order_conflict(u, u.cpu_arr[w as int].owning_ctn, u.prc_mp[u.cpu_arr[w as int].current_prc->Some_0].depth),
    ensures alloc_quota_4k_syscall_result(u, mid, w, amount) != RetValueType::ErrorContainerLockOrderConflict,
{}

/// Finding about `unmap_4k`: when the cpu already reads the cpu set of its container, its whole-PCID flush step may leave
/// the user state unchanged, so the step relation lets the cpu flush forever without progress and no measure on the
/// user state decreases on every own step of `unmap_4k`.
pub proof fn unmap_4k_flush_pre_and_cpu_set_read_implies_flush_stutter(u: KernelU, c: CpuId)
    requires
        unmap_4k_flush_step_pre(u, c),
        TLB_FLUSH_VA_RANGE_MAX_PAGES_4K < cur_thread(u, c).syscall_progress->Some_0->Unmap4k_range.len,
        u.ctn_mp[cur_thread(u, c).owning_ctn].cpu_set_lock.read_held_by(c),
    ensures labeled_step(StepLabel::Unmap4kTlbFlush, u, u, c),
{
    reveal(unmap_4k_flush_step_pre);
    reveal(current_process_tlb_flush_step);
    let ctn = cur_thread(u, c).owning_ctn;
    let lock = u.ctn_mp[ctn].cpu_set_lock;
    assert(lock.with_reader(c) == lock) by { assert(lock.readers().insert(c) =~= lock->readers); };
    assert(u.ctn_mp.insert(ctn, ContainerU { cpu_set_lock: lock.with_reader(c), ..u.ctn_mp[ctn] }) =~= u.ctn_mp);
}
} // verus!
