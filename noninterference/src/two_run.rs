//! Two-run noninterference: step consistency. For each `StepLabel` taken by a cpu of `b`, equal views of `b` before the step in
//! two runs give equal views after it, given the step's open choice (`step_choice`) and the objects outside `b` it reads
//! (`peer_objects_agree`).
//!
//! Worker guide.
//! - Ownership. A label belongs to the `ni_*.rs` file holding its `*_step_lr` lemma (`Merge2m` and `Split2m` belong to
//!   `ni_alloc_quota.rs`). Edit only your own files. This file is frozen: it dispatches to `<family>_step_choice` and
//!   `<family>_peer_objects_agree` at the top of each family file, where you replace the `_ =>` default label by label.
//! - Name. `<step>_steps_from_equal_views_implies_equal_views`, where `<step>` is the prefix of the label's `*_step_lr` lemma.
//!   A label with a choice arm inserts `_and_<what the choice is>` (`entry`, `directory`, `quotas`, ...), and one with a peer arm
//!   inserts `_and_peer_objects`, before `_implies`. Place it right after its `*_step_lr` lemma.
//! - Signature: `(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId, <label fields in StepLabel order>,
//!   b: RwLockContainerPtr)`. Premises, for every label, in this order:
//!   `kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2)`; `u1.container_map.dom().contains(b), steps_in_domain(u1, cpu_id, b)`;
//!   `domain_view(u1, b) =~~= domain_view(u2, b)`; the label's step pre and step for `u1`/`n1`, then for `u2`/`n2`, exactly as in
//!   `labeled_step`; `step_choice(<label>, u1, n1, cpu_id, b) == step_choice(<label>, u2, n2, cpu_id, b)`;
//!   `peer_objects_agree(<label>, u1, u2, cpu_id)`. Ensures `domain_view(n1, b) =~~= domain_view(n2, b)`. `ThreadExitDrop` and
//!   `ThreadExitRelease` also take `kernel_u_ownership_wf(n1), kernel_u_ownership_wf(n2)`, which every trace gives.
//! - Light template (`alloc_quota_4k_steps_from_equal_views_implies_equal_views`, `unmap_4k_refund_steps_from_equal_views_and_quotas_implies_equal_views`):
//!   a local closure `post(v: DomainView[, choice: StepChoice])` that builds the post-view from the pre-view `v` alone (take
//!   pointers from `v.cpus[cpu_id]`, never from `u1`), then one assert per run, `domain_view(n_r, b) =~~= post(domain_view(u_r, b)[,
//!   step_choice(.., u_r, n_r, ..)])`, with the reveals of the label's `*_step_lr` lemma. Equality across runs is then congruence.
//! - Heavy template (`ipc_rendezvous_steps_from_equal_views_and_peer_objects_implies_equal_views`), for a label whose light
//!   version exceeds the default rlimit: an opaque spec `<step>_post_view(v: DomainView, cpu_id, <label fields>[, choice][, inputs])`,
//!   when the post-view reads objects outside `v` an open spec `<step>_post_view_inputs(u, n, cpu_id, <label fields>, b)`, and a
//!   per-run lemma `<step>_step_implies_domain_view_is_post_view(u, n, cpu_id, <label fields>, b)` requiring
//!   `kernel_u_ownership_wf(u), u.container_map.dom().contains(b), steps_in_domain(u, cpu_id, b)` and the step, ensuring
//!   `domain_view(n, b) == <step>_post_view(..)`. The two-run lemma establishes the run-2 premises, proves the inputs equal from
//!   `peer_objects_agree`, and calls the per-run lemma twice.
//! - Never weaken a statement. Read the label's step spec: every value of the post-state that lies in `domain_view` must be a
//!   function of the pre-view, the label fields and, for an object outside `b`, a `peer_objects_agree` premise. A value read from
//!   `new_u` (a fresh pointer or frame, a level, an amount, an index, a disjunction) gets a `step_choice` arm whose value fixes it;
//!   a value read from an object outside `b` gets a `peer_objects_agree` arm. Report every arm you add, and every lemma you cannot
//!   prove, with the spec line responsible.
//! - Limits: the default rlimit, no `#[verifier::rlimit]` or `spinoff_prover`, no function above 10 s SMT under `--time-expanded`
//!   (per-function times come from `--output-json`), no `exists`/`choose`, no unproved facts.

use vstd::prelude::*;
use crate::*;
use crate::{ni_alloc_quota::*, ni_return_quota::*, ni_cpu_hotplug::*, ni_env::*, ni_iommu_map_4k::*, ni_iommu_unmap_4k::*, ni_ipc::*, ni_kill_container::*,
    ni_kill_process::*, ni_kill_empty::*, ni_mmap_1g::*, ni_mmap_2m::*, ni_mmap_4k::*, ni_new_container::*, ni_new_endpoint::*, ni_new_process::*, ni_new_thread::*,
    ni_pci::*, ni_pci_bar::*, ni_rebalance::*, ni_schedule::*, ni_set_pager::*, ni_share_4k::*, ni_share_caller_4k::*, ni_thread_exit::*, ni_trap::*,
    ni_unmap_1g::*, ni_unmap_2m::*, ni_unmap_4k::*, ni_unmap_caller_4k::*, ni_container_lock::*};

verus! {
/// The part of a step's post-state that its specification leaves open and that lies in the view of `b`: the frame and flags
/// of a new leaf entry, the pointer of a new object, the continue bit of a merge or split section, the directory level and
/// window locks a directory step installs, the quota of `b`'s containers after a refund, or the killed thread and descriptor a
/// reclaim step takes, the pages a step moves between two containers of `b`, the pointers and pages of a new container, or the
/// progress, target window locks (when the target lies in `b`) and moved pages of a share directory step. `None` for steps whose
/// post-view of `b` is fixed by their pre-view and label.
pub ghost enum StepChoice {
    None, Entry(MapEntry), Thread(RwLockThreadPtr), Endpoint(RwLockEndpointPtr), Process(RwLockProcessPtr, RwLockContainerPtr),
    Container(RwLockContainerPtr), Held(bool), Directory(SyscallProgress, Map<WindowVa, LockStateU>),
    Quotas(Map<RwLockContainerPtr, (usize, usize, usize)>, Option<ThreadU>), KillQuotas(Map<RwLockContainerPtr, (usize, usize, usize)>, (usize, usize, usize)),
    Reclaim(RwLockThreadPtr, int),
    Pages(Set<PagePtr>), ContainerCreated(RwLockContainerPtr, RwLockProcessPtr, RwLockCpuSetPtr, Set<PagePtr>),
    ShareDirectory(SyscallProgress, Option<Map<WindowVa, LockStateU>>, Set<PagePtr>),
}

/// The open choice of the step `label` taken on cpu `cpu_id` from `old_u` to `new_u`, as seen by `b`: the family function of the
/// `ni_*.rs` file that holds the label's local-respect lemma.
pub open spec fn step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        StepLabel::ContainerLock | StepLabel::ContainerRelease => container_lock_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::AllocQuota4k { .. } | StepLabel::AllocThreadQuota4k { .. } | StepLabel::AllocQuota2m { .. } |
            StepLabel::AllocThreadQuota2m { .. } | StepLabel::AllocQuota1g { .. } | StepLabel::AllocThreadQuota1g { .. } |
            StepLabel::ReturnQuota4k { .. } | StepLabel::ReturnThreadQuota4k { .. } | StepLabel::ReturnQuota2m { .. } | StepLabel::ReturnThreadQuota2m { .. } |
            StepLabel::ReturnQuota1g { .. } | StepLabel::ReturnThreadQuota1g { .. } | StepLabel::Merge2m |
            StepLabel::Split2m => alloc_quota_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::CpuOfflineRequest { .. } | StepLabel::CpuOfflineCheckHold | StepLabel::CpuOfflineCheck { .. } |
            StepLabel::CpuOfflineCheckRelease | StepLabel::CpuOnline { .. } | StepLabel::CpuOfflineRequestChild { .. } |
            StepLabel::CpuOnlineChild { .. } => cpu_hotplug_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::CpuTlbFilled { .. } | StepLabel::IommuTlbFilled { .. } | StepLabel::IommuContextCacheFilled => env_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::IommuMap4kEnter { .. } | StepLabel::IommuMap4kDirectory | StepLabel::IommuMap4kLeaf | StepLabel::IommuMap4kExit => iommu_map_4k_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::IommuUnmap4kEnter { .. } | StepLabel::IommuUnmap4kLeaf | StepLabel::IommuUnmap4kFlush | StepLabel::IommuUnmap4kRefund |
            StepLabel::IommuUnmap4kExit => iommu_unmap_4k_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::IpcBlock { .. } | StepLabel::IpcRendezvous { .. } | StepLabel::IpcCallHandoff { .. } | StepLabel::IpcAcceptCall { .. } |
            StepLabel::IpcReplyHandoff { .. } | StepLabel::IpcReplyDanglingCallerLocked | StepLabel::IpcReplyDanglingCallerFreed |
            StepLabel::IpcReplyWake { .. } |
            StepLabel::IpcEndpointTransit { .. } | StepLabel::IpcEndpointFinish | StepLabel::IpcPagesEnter { .. } |
            StepLabel::IpcPagesLockTables { .. } | StepLabel::IpcPagesCheck { .. } | StepLabel::IpcPagesDowngrade | StepLabel::IpcPagesUnlockTables |
            StepLabel::IpcPagesFinish { .. } => ipc_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::KillContainerEnter { .. } | StepLabel::KillContainerMarkChild | StepLabel::KillContainerMarkRoot |
            StepLabel::KillContainerRetireRoot | StepLabel::KillContainerCpus | StepLabel::KillContainerMoveCpu | StepLabel::KillContainerPages |
            StepLabel::KillContainerMovePage { .. } | StepLabel::KillContainerRetireStage | StepLabel::KillContainerRetire |
            StepLabel::KillContainerFinish => kill_container_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::KillProcessEnter { .. } | StepLabel::KillProcessMarkChild | StepLabel::KillProcessDangling | StepLabel::KillProcessMarkThread |
            StepLabel::KillProcessDequeueScheduled | StepLabel::KillProcessDequeueEndpoint | StepLabel::KillProcessMarkCpu | StepLabel::KillProcessCpuToIdle |
            StepLabel::KillProcessUnlink | StepLabel::KillProcessDescriptorDropped | StepLabel::KillProcessCallerWoken |
            StepLabel::KillProcessDeadCallerLocked | StepLabel::KillProcessDeadCallerFreed | StepLabel::KillProcessWaitingDescriptorDropped |
            StepLabel::KillProcessWaitingEndpointReleased | StepLabel::KillProcessWaitingEndpointReleasedToKiller |
            StepLabel::KillProcessDanglingCallerWoken |
            StepLabel::KillProcessDanglingCallerFreed | StepLabel::KillProcessLockDeadCaller | StepLabel::KillProcessDanglingReclaimed | StepLabel::KillProcessEndpointReleased |
            StepLabel::KillProcessDanglingReclaimedToKiller | StepLabel::KillProcessEndpointReleasedToKiller |
            StepLabel::KillProcessLockTable | StepLabel::KillProcessTableHidden | StepLabel::KillProcessTlbCleared | StepLabel::KillProcessFlushed |
            StepLabel::KillProcessUnownFunctions | StepLabel::KillProcessIommuLeaf | StepLabel::KillProcessRefund | StepLabel::KillProcessQuota |
            StepLabel::KillProcessUnlockTable | StepLabel::KillProcessZombify | StepLabel::KillProcessZombieVictim |
            StepLabel::KillProcessZombieRetire | StepLabel::KillProcessRetire | StepLabel::KillProcessFinish => kill_process_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Mmap1gEnter { .. } | StepLabel::Mmap1gHide | StepLabel::Mmap1gFlush | StepLabel::Mmap1gFlushed | StepLabel::Mmap1gReclaim |
            StepLabel::Mmap1gDirectory | StepLabel::Mmap1gLeaf | StepLabel::Mmap1gExit => mmap_1g_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Mmap2mHold { .. } | StepLabel::Mmap2mEnter { .. } | StepLabel::Map2mDirectory | StepLabel::Mmap2mDowngrade |
            StepLabel::Mmap2mFlush | StepLabel::Mmap2mFlushed | StepLabel::Mmap2mL1Reclaim | StepLabel::Mmap2mLeaf | StepLabel::Mmap2mExit |
            StepLabel::Mmap2mRelease => mmap_2m_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Mmap4kHold { .. } | StepLabel::Mmap4kEnter { .. } | StepLabel::Map4kDirectory | StepLabel::Mmap4kDowngrade |
            StepLabel::Mmap4kLeaf | StepLabel::Mmap4kExit | StepLabel::Mmap4kRelease => mmap_4k_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::NewContainerEnter { .. } | StepLabel::NewContainerPublish | StepLabel::NewContainerFinish | StepLabel::NewContainerChildRelease =>
            new_container_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::NewEndpointEnter { .. } | StepLabel::NewEndpointFinish => new_endpoint_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::NewProcessEnter { .. } | StepLabel::NewProcessSharePcidEnter { .. } | StepLabel::NewProcessPublish | StepLabel::NewProcessFinish =>
            new_process_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::NewThreadEnter { .. } | StepLabel::NewThreadFinish => new_thread_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::PciAttach { .. } | StepLabel::PciClaim { .. } => pci_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::MapPciBar4kEnter { .. } | StepLabel::MapPciBar4kDirectory | StepLabel::MapPciBar4kExit { .. } |
            StepLabel::MapPciBar2mEnter { .. } | StepLabel::MapPciBar2mDirectory | StepLabel::MapPciBar2mFlush | StepLabel::MapPciBar2mFlushed |
            StepLabel::MapPciBar2mL1Reclaim | StepLabel::MapPciBar2mExit { .. } | StepLabel::UnmapPciBar4kHide { .. } |
            StepLabel::UnmapPciBar4kFlush | StepLabel::UnmapPciBar4kFlushed | StepLabel::UnmapPciBar4kExit { .. } |
            StepLabel::UnmapPciBar2mHide { .. } | StepLabel::UnmapPciBar2mFlush | StepLabel::UnmapPciBar2mFlushed |
            StepLabel::UnmapPciBar2mExit { .. } => pci_bar_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::RebalancePull | StepLabel::OrphanPull { .. } => rebalance_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Schedule { .. } => schedule_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::SetPager { .. } => set_pager_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Share4kDirectory | StepLabel::Share4kLeaf => share_4k_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::ShareCaller4kHold { .. } | StepLabel::ShareCaller4kEnter { .. } | StepLabel::ShareCaller4kDowngrade |
            StepLabel::ShareCaller4kExit | StepLabel::ShareCaller4kRelease => share_caller_4k_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::ThreadExitEnter | StepLabel::ThreadExitEnterHeld | StepLabel::ThreadExitDanglingCallerLocked |
            StepLabel::ThreadExitDrop | StepLabel::ThreadExitRelease | StepLabel::ThreadExitLockTable | StepLabel::ThreadExitTableHidden |
            StepLabel::ThreadExitTlbFlush | StepLabel::ThreadExitFlushed | StepLabel::ThreadExitUnown | StepLabel::ThreadExitIommuLeaf |
            StepLabel::ThreadExitRefund | StepLabel::ThreadExitQuota | StepLabel::ThreadExitUnlockTable |
            StepLabel::ThreadExitFinish | StepLabel::ThreadExitZombie => thread_exit_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::TrapEnter | StepLabel::TrapReturn | StepLabel::TrapDivert | StepLabel::RegsChanged { .. } | StepLabel::FpRegsChanged { .. } |
            StepLabel::TrapReturnValuesWritten { .. } => trap_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Unmap1gEnter { .. } | StepLabel::Unmap1gLeaf | StepLabel::Unmap1gTlbFlush | StepLabel::Unmap1gFlushed | StepLabel::Unmap1gRefund |
            StepLabel::Unmap1gExit => unmap_1g_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Unmap2mEnter { .. } | StepLabel::Unmap2mLeaf | StepLabel::Unmap2mTlbFlush | StepLabel::Unmap2mTlbVaFlush |
            StepLabel::Unmap2mFlushed | StepLabel::Unmap2mRefund | StepLabel::Unmap2mExit => unmap_2m_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::Unmap4kEnter { .. } | StepLabel::Unmap4kLeaf | StepLabel::Unmap4kTlbFlush | StepLabel::Unmap4kTlbVaFlush |
            StepLabel::Unmap4kFlushed | StepLabel::Unmap4kRefund | StepLabel::Unmap4kExit => unmap_4k_step_choice(label, old_u, new_u, cpu_id, b),
        StepLabel::UnmapCaller4kEnter { .. } | StepLabel::UnmapCaller4kLeaf | StepLabel::UnmapCaller4kTlbFlush | StepLabel::UnmapCaller4kTlbVaFlush |
            StepLabel::UnmapCaller4kFlushed | StepLabel::UnmapCaller4kRefund | StepLabel::UnmapCaller4kExit => unmap_caller_4k_step_choice(label, old_u, new_u, cpu_id, b),
    }
}

/// The objects outside the stepping cpu's domain that the step `label` reads in `u1`, equal in `u2`: the family function of the
/// `ni_*.rs` file that holds the label's local-respect lemma.
pub open spec fn peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        StepLabel::ContainerLock | StepLabel::ContainerRelease => container_lock_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::AllocQuota4k { .. } | StepLabel::AllocThreadQuota4k { .. } | StepLabel::AllocQuota2m { .. } |
            StepLabel::AllocThreadQuota2m { .. } | StepLabel::AllocQuota1g { .. } | StepLabel::AllocThreadQuota1g { .. } |
            StepLabel::ReturnQuota4k { .. } | StepLabel::ReturnThreadQuota4k { .. } | StepLabel::ReturnQuota2m { .. } | StepLabel::ReturnThreadQuota2m { .. } |
            StepLabel::ReturnQuota1g { .. } | StepLabel::ReturnThreadQuota1g { .. } | StepLabel::Merge2m |
            StepLabel::Split2m => alloc_quota_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::CpuOfflineRequest { .. } | StepLabel::CpuOfflineCheckHold | StepLabel::CpuOfflineCheck { .. } |
            StepLabel::CpuOfflineCheckRelease | StepLabel::CpuOnline { .. } | StepLabel::CpuOfflineRequestChild { .. } |
            StepLabel::CpuOnlineChild { .. } => cpu_hotplug_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::CpuTlbFilled { .. } | StepLabel::IommuTlbFilled { .. } | StepLabel::IommuContextCacheFilled => env_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::IommuMap4kEnter { .. } | StepLabel::IommuMap4kDirectory | StepLabel::IommuMap4kLeaf | StepLabel::IommuMap4kExit => iommu_map_4k_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::IommuUnmap4kEnter { .. } | StepLabel::IommuUnmap4kLeaf | StepLabel::IommuUnmap4kFlush | StepLabel::IommuUnmap4kRefund |
            StepLabel::IommuUnmap4kExit => iommu_unmap_4k_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::IpcBlock { .. } | StepLabel::IpcRendezvous { .. } | StepLabel::IpcCallHandoff { .. } | StepLabel::IpcAcceptCall { .. } |
            StepLabel::IpcReplyHandoff { .. } | StepLabel::IpcReplyDanglingCallerLocked | StepLabel::IpcReplyDanglingCallerFreed |
            StepLabel::IpcReplyWake { .. } |
            StepLabel::IpcEndpointTransit { .. } | StepLabel::IpcEndpointFinish | StepLabel::IpcPagesEnter { .. } |
            StepLabel::IpcPagesLockTables { .. } | StepLabel::IpcPagesCheck { .. } | StepLabel::IpcPagesDowngrade | StepLabel::IpcPagesUnlockTables |
            StepLabel::IpcPagesFinish { .. } => ipc_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::KillContainerEnter { .. } | StepLabel::KillContainerMarkChild | StepLabel::KillContainerMarkRoot |
            StepLabel::KillContainerRetireRoot | StepLabel::KillContainerCpus | StepLabel::KillContainerMoveCpu | StepLabel::KillContainerPages |
            StepLabel::KillContainerMovePage { .. } | StepLabel::KillContainerRetireStage | StepLabel::KillContainerRetire |
            StepLabel::KillContainerFinish => kill_container_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::KillProcessEnter { .. } | StepLabel::KillProcessMarkChild | StepLabel::KillProcessDangling | StepLabel::KillProcessMarkThread |
            StepLabel::KillProcessDequeueScheduled | StepLabel::KillProcessDequeueEndpoint | StepLabel::KillProcessMarkCpu | StepLabel::KillProcessCpuToIdle |
            StepLabel::KillProcessUnlink | StepLabel::KillProcessDescriptorDropped | StepLabel::KillProcessCallerWoken |
            StepLabel::KillProcessDeadCallerLocked | StepLabel::KillProcessDeadCallerFreed | StepLabel::KillProcessWaitingDescriptorDropped |
            StepLabel::KillProcessWaitingEndpointReleased | StepLabel::KillProcessWaitingEndpointReleasedToKiller |
            StepLabel::KillProcessDanglingCallerWoken |
            StepLabel::KillProcessDanglingCallerFreed | StepLabel::KillProcessLockDeadCaller | StepLabel::KillProcessDanglingReclaimed | StepLabel::KillProcessEndpointReleased |
            StepLabel::KillProcessDanglingReclaimedToKiller | StepLabel::KillProcessEndpointReleasedToKiller |
            StepLabel::KillProcessLockTable | StepLabel::KillProcessTableHidden | StepLabel::KillProcessTlbCleared | StepLabel::KillProcessFlushed |
            StepLabel::KillProcessUnownFunctions | StepLabel::KillProcessIommuLeaf | StepLabel::KillProcessRefund | StepLabel::KillProcessQuota |
            StepLabel::KillProcessUnlockTable | StepLabel::KillProcessZombify | StepLabel::KillProcessZombieVictim |
            StepLabel::KillProcessZombieRetire | StepLabel::KillProcessRetire | StepLabel::KillProcessFinish => kill_process_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Mmap1gEnter { .. } | StepLabel::Mmap1gHide | StepLabel::Mmap1gFlush | StepLabel::Mmap1gFlushed | StepLabel::Mmap1gReclaim |
            StepLabel::Mmap1gDirectory | StepLabel::Mmap1gLeaf | StepLabel::Mmap1gExit => mmap_1g_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Mmap2mHold { .. } | StepLabel::Mmap2mEnter { .. } | StepLabel::Map2mDirectory | StepLabel::Mmap2mDowngrade |
            StepLabel::Mmap2mFlush | StepLabel::Mmap2mFlushed | StepLabel::Mmap2mL1Reclaim | StepLabel::Mmap2mLeaf | StepLabel::Mmap2mExit |
            StepLabel::Mmap2mRelease => mmap_2m_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Mmap4kHold { .. } | StepLabel::Mmap4kEnter { .. } | StepLabel::Map4kDirectory | StepLabel::Mmap4kDowngrade |
            StepLabel::Mmap4kLeaf | StepLabel::Mmap4kExit | StepLabel::Mmap4kRelease => mmap_4k_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::NewContainerEnter { .. } | StepLabel::NewContainerPublish | StepLabel::NewContainerFinish | StepLabel::NewContainerChildRelease =>
            new_container_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::NewEndpointEnter { .. } | StepLabel::NewEndpointFinish => new_endpoint_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::NewProcessEnter { .. } | StepLabel::NewProcessSharePcidEnter { .. } | StepLabel::NewProcessPublish | StepLabel::NewProcessFinish =>
            new_process_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::NewThreadEnter { .. } | StepLabel::NewThreadFinish => new_thread_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::PciAttach { .. } | StepLabel::PciClaim { .. } => pci_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::MapPciBar4kEnter { .. } | StepLabel::MapPciBar4kDirectory | StepLabel::MapPciBar4kExit { .. } |
            StepLabel::MapPciBar2mEnter { .. } | StepLabel::MapPciBar2mDirectory | StepLabel::MapPciBar2mFlush | StepLabel::MapPciBar2mFlushed |
            StepLabel::MapPciBar2mL1Reclaim | StepLabel::MapPciBar2mExit { .. } | StepLabel::UnmapPciBar4kHide { .. } |
            StepLabel::UnmapPciBar4kFlush | StepLabel::UnmapPciBar4kFlushed | StepLabel::UnmapPciBar4kExit { .. } |
            StepLabel::UnmapPciBar2mHide { .. } | StepLabel::UnmapPciBar2mFlush | StepLabel::UnmapPciBar2mFlushed |
            StepLabel::UnmapPciBar2mExit { .. } => pci_bar_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::RebalancePull | StepLabel::OrphanPull { .. } => rebalance_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Schedule { .. } => schedule_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::SetPager { .. } => set_pager_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Share4kDirectory | StepLabel::Share4kLeaf => share_4k_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::ShareCaller4kHold { .. } | StepLabel::ShareCaller4kEnter { .. } | StepLabel::ShareCaller4kDowngrade |
            StepLabel::ShareCaller4kExit | StepLabel::ShareCaller4kRelease => share_caller_4k_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::ThreadExitEnter | StepLabel::ThreadExitEnterHeld | StepLabel::ThreadExitDanglingCallerLocked |
            StepLabel::ThreadExitDrop | StepLabel::ThreadExitRelease | StepLabel::ThreadExitLockTable | StepLabel::ThreadExitTableHidden |
            StepLabel::ThreadExitTlbFlush | StepLabel::ThreadExitFlushed | StepLabel::ThreadExitUnown | StepLabel::ThreadExitIommuLeaf |
            StepLabel::ThreadExitRefund | StepLabel::ThreadExitQuota | StepLabel::ThreadExitUnlockTable |
            StepLabel::ThreadExitFinish | StepLabel::ThreadExitZombie => thread_exit_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::TrapEnter | StepLabel::TrapReturn | StepLabel::TrapDivert | StepLabel::RegsChanged { .. } | StepLabel::FpRegsChanged { .. } |
            StepLabel::TrapReturnValuesWritten { .. } => trap_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Unmap1gEnter { .. } | StepLabel::Unmap1gLeaf | StepLabel::Unmap1gTlbFlush | StepLabel::Unmap1gFlushed | StepLabel::Unmap1gRefund |
            StepLabel::Unmap1gExit => unmap_1g_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Unmap2mEnter { .. } | StepLabel::Unmap2mLeaf | StepLabel::Unmap2mTlbFlush | StepLabel::Unmap2mTlbVaFlush |
            StepLabel::Unmap2mFlushed | StepLabel::Unmap2mRefund | StepLabel::Unmap2mExit => unmap_2m_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::Unmap4kEnter { .. } | StepLabel::Unmap4kLeaf | StepLabel::Unmap4kTlbFlush | StepLabel::Unmap4kTlbVaFlush |
            StepLabel::Unmap4kFlushed | StepLabel::Unmap4kRefund | StepLabel::Unmap4kExit => unmap_4k_peer_objects_agree(label, u1, u2, cpu_id),
        StepLabel::UnmapCaller4kEnter { .. } | StepLabel::UnmapCaller4kLeaf | StepLabel::UnmapCaller4kTlbFlush | StepLabel::UnmapCaller4kTlbVaFlush |
            StepLabel::UnmapCaller4kFlushed | StepLabel::UnmapCaller4kRefund | StepLabel::UnmapCaller4kExit => unmap_caller_4k_peer_objects_agree(label, u1, u2, cpu_id),
    }
}

/// The choice of a refund that raises the quota of one container on the stepping thread's container chain or the thread's own
/// quota: the quotas of `b`'s containers afterwards and, when the thread lies in `b`, the thread afterwards.
pub open spec fn container_quota_refund_choice(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    let thrd_ptr = old_u.cpu_arr[cpu_id as int].current_thrd->Some_0;
    let in_b = new_u.ctn_mp.dom().filter(|c: RwLockContainerPtr| in_domain(new_u, b, c));
    let quotas = Map::new(in_b, |c: RwLockContainerPtr| (new_u.ctn_mp[c].quota_4k, new_u.ctn_mp[c].quota_2m, new_u.ctn_mp[c].quota_1g));
    StepChoice::Quotas(quotas, if in_domain(new_u, b, old_u.thrd_mp[thrd_ptr].owning_ctn) { Some(new_u.thrd_mp[thrd_ptr]) } else { None })
}

/// A trace of the pairwise isolated domains `domains`: the hypotheses of
/// `pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged` other than the domain `b` and the indices `m` and `n`.
pub open spec fn isolated_domains_trace(us: Seq<KernelU>, labels: Seq<StepLabel>, cpus: Seq<CpuId>, steppers: Seq<RwLockContainerPtr>, domains: Set<RwLockContainerPtr>) -> bool {
    &&& us.len() == labels.len() + 1
    &&& cpus.len() == labels.len()
    &&& steppers.len() == labels.len()
    &&& forall|x: RwLockContainerPtr, y: RwLockContainerPtr| #![trigger isolated(us[0], x, y)] domains.contains(x) && domains.contains(y) && x != y ==> isolated(us[0], x, y)
    &&& forall|i: int| #![trigger labels[i]] 0 <= i < labels.len() ==> {
        let u = us[i];
        let x = steppers[i];
        let progress = u.thrd_mp[u.cpu_arr[cpus[i] as int].current_thrd->Some_0].syscall_progress->Some_0;
        let peer = progress->IpcEndpoint_peer;
        let payload = u.thrd_mp[peer].edp_descriptors[u.thrd_mp[peer].ipc_payload->Endpoint_edp_idx as int]->Some_0;
        let source = u.thrd_mp[share_4k_objects(u, cpus[i]).source_thrd].owning_prc;
        &&& domains.contains(x)
        &&& kernel_u_ownership_wf(u)
        &&& kernel_u_ownership_wf(us[i + 1])
        &&& steps_in_domain(u, cpus[i], x)
        &&& labeled_step(labels[i], u, us[i + 1], cpus[i])
        &&& forall|y: RwLockContainerPtr| #![trigger domains.contains(y)] domains.contains(y) && y != x ==> {
            &&& labels[i] is IpcEndpointFinish && !progress->IpcEndpoint_caller_sends && !in_domain(u, x, u.thrd_mp[peer].owning_ctn) ==> {
                &&& forall|t: RwLockThreadPtr, j: EndpointIdx| #![trigger u.edp_mp[payload].owning_thrds.contains((t, j))]
                    u.edp_mp[payload].owning_thrds.contains((t, j)) ==> !in_domain(u, y, u.thrd_mp[t].owning_ctn)
                &&& forall|j: int| #![trigger u.edp_mp[payload].queue[j]]
                    0 <= j < u.edp_mp[payload].queue.len() ==> !in_domain(u, y, u.thrd_mp[u.edp_mp[payload].queue[j]].owning_ctn)
            }
            &&& labels[i] is Share4kLeaf && !in_domain(u, x, u.prc_mp[source].owning_ctn) ==> {
                let shared = u.prc_mp[source].pt->Some_0.mapping_4k[progress->Share4k_source_range.view()[progress->Share4k_shared as int]].addr;
                &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_4k[v]]
                    u.prc_mp.dom().contains(q) && in_domain(u, y, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some && u.prc_mp[q].pt->Some_0.mapping_4k.dom().contains(v)
                        ==> u.prc_mp[q].pt->Some_0.mapping_4k[v].addr != shared
                &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].it->Some_0.mapping_4k[v]]
                    u.prc_mp.dom().contains(q) && in_domain(u, y, u.prc_mp[q].owning_ctn) && u.prc_mp[q].it is Some && u.prc_mp[q].it->Some_0.mapping_4k.dom().contains(v)
                        ==> u.prc_mp[q].it->Some_0.mapping_4k[v].addr != shared
                &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_2m[v]]
                    u.prc_mp.dom().contains(q) && in_domain(u, y, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some && u.prc_mp[q].pt->Some_0.mapping_2m.dom().contains(v)
                        ==> !(u.prc_mp[q].pt->Some_0.mapping_2m[v].addr <= shared < u.prc_mp[q].pt->Some_0.mapping_2m[v].addr + 0x200000)
                &&& forall|q: RwLockProcessPtr, v: VAddr| #![trigger u.prc_mp[q].pt->Some_0.mapping_1g[v]]
                    u.prc_mp.dom().contains(q) && in_domain(u, y, u.prc_mp[q].owning_ctn) && u.prc_mp[q].pt is Some && u.prc_mp[q].pt->Some_0.mapping_1g.dom().contains(v)
                        ==> !(u.prc_mp[q].pt->Some_0.mapping_1g[v].addr <= shared < u.prc_mp[q].pt->Some_0.mapping_1g[v].addr + 0x4000_0000)
            }
        }
    }
}

/// The first state between the `k - 1`-th and the `k`-th listed step: the state after step `idx[k - 1]`, or the first state.
pub open spec fn segment_lo(idx: Seq<int>, k: int) -> int { if k == 0 { 0 } else { idx[k - 1] + 1 } }

/// The last state between the `k - 1`-th and the `k`-th listed step of a trace of `n` steps: the state before step `idx[k]`, or
/// the last state.
pub open spec fn segment_hi(idx: Seq<int>, n: int, k: int) -> int { if k == idx.len() { n } else { idx[k] } }

/// `idx` lists, in increasing order, exactly the steps of `steppers` taken by `b`: no step between two listed ones is taken by `b`.
pub open spec fn domain_steps_listed(steppers: Seq<RwLockContainerPtr>, b: RwLockContainerPtr, idx: Seq<int>) -> bool {
    &&& forall|k: int| #![trigger idx[k]] 0 <= k < idx.len() ==> 0 <= idx[k] < steppers.len() && steppers[idx[k]] == b
    &&& forall|k: int, l: int| #![trigger idx[k], idx[l]] 0 <= k < l < idx.len() ==> idx[k] < idx[l]
    &&& forall|k: int, i: int| #![trigger segment_lo(idx, k), steppers[i]]
        0 <= k <= idx.len() && segment_lo(idx, k) <= i < segment_hi(idx, steppers.len() as int, k) ==> steppers[i] != b
}

/// Equal views of `b` and the same step `label` on a cpu of `b`, making the same open choice and reading equal objects outside `b`,
/// give equal views of `b` afterwards: the step-consistency lemma of `label`.
pub proof fn labeled_steps_from_equal_views_implies_equal_views(label: StepLabel, u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), kernel_u_ownership_wf(n1), kernel_u_ownership_wf(n2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        labeled_step(label, u1, n1, cpu_id), labeled_step(label, u2, n2, cpu_id),
        step_choice(label, u1, n1, cpu_id, b) == step_choice(label, u2, n2, cpu_id, b),
        peer_objects_agree(label, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    match label {
        StepLabel::Mmap4kHold { range } => mmap_4k_hold_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range, b),
        StepLabel::Mmap4kEnter { range, phase } => mmap_4k_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range, phase, b),
        StepLabel::Map4kDirectory => mmap_4k_directory_steps_from_equal_views_and_directory_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap4kDowngrade => mmap_4k_downgrade_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap4kLeaf => mmap_4k_leaf_steps_from_equal_views_and_entry_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap4kExit => mmap_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap4kRelease => mmap_4k_release_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap4kEnter { range } => unmap_4k_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range, b),
        StepLabel::Unmap4kLeaf => unmap_4k_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap4kTlbFlush => unmap_4k_tlb_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap4kTlbVaFlush => unmap_4k_tlb_va_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap4kFlushed => unmap_4k_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap4kRefund => unmap_4k_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap4kExit => unmap_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mHold { range_2m } => mmap_2m_hold_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range_2m, b),
        StepLabel::Mmap2mEnter { range_2m, phase_2m } => mmap_2m_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range_2m, phase_2m, b),
        StepLabel::Map2mDirectory => mmap_2m_directory_steps_from_equal_views_and_directory_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mDowngrade => mmap_2m_downgrade_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mFlush => mmap_2m_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mFlushed => mmap_2m_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mL1Reclaim => mmap_2m_l1_reclaim_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mLeaf => mmap_2m_leaf_steps_from_equal_views_and_entry_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mExit => mmap_2m_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap2mRelease => mmap_2m_release_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap2mEnter { range_2m } => unmap_2m_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range_2m, b),
        StepLabel::Unmap2mLeaf => unmap_2m_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap2mTlbFlush => unmap_2m_tlb_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap2mTlbVaFlush => unmap_2m_tlb_va_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap2mFlushed => unmap_2m_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap2mRefund => unmap_2m_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap2mExit => unmap_2m_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap1gEnter { range_1g } => mmap_1g_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range_1g, b),
        StepLabel::Mmap1gHide => mmap_1g_hide_steps_from_equal_views_and_directory_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap1gFlush => mmap_1g_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap1gFlushed => mmap_1g_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap1gReclaim => mmap_1g_reclaim_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap1gDirectory => mmap_1g_directory_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap1gLeaf => mmap_1g_leaf_steps_from_equal_views_and_entry_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Mmap1gExit => mmap_1g_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap1gEnter { range_1g } => unmap_1g_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range_1g, b),
        StepLabel::Unmap1gLeaf => unmap_1g_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap1gTlbFlush => unmap_1g_tlb_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap1gFlushed => unmap_1g_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap1gRefund => unmap_1g_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Unmap1gExit => unmap_1g_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IommuMap4kEnter { va_range, iova_range } => iommu_map_4k_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, va_range, iova_range, b),
        StepLabel::IommuMap4kDirectory => iommu_map_4k_directory_steps_from_equal_views_and_directory_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IommuMap4kLeaf => iommu_map_4k_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IommuMap4kExit => iommu_map_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IommuUnmap4kEnter { iova_range } => iommu_unmap_4k_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, iova_range, b),
        StepLabel::IommuUnmap4kLeaf => iommu_unmap_4k_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IommuUnmap4kFlush => iommu_unmap_4k_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IommuUnmap4kRefund => iommu_unmap_4k_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IommuUnmap4kExit => iommu_unmap_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ContainerLock => container_lock_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ContainerRelease => container_release_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::AllocQuota4k { alloc_amount } => alloc_quota_4k_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, alloc_amount, b),
        StepLabel::AllocThreadQuota4k { alloc_amount } => alloc_thread_quota_4k_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, alloc_amount, b),
        StepLabel::AllocQuota2m { alloc_amount } => alloc_quota_2m_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, alloc_amount, b),
        StepLabel::AllocThreadQuota2m { alloc_amount } => alloc_thread_quota_2m_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, alloc_amount, b),
        StepLabel::AllocQuota1g { alloc_amount } => alloc_quota_1g_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, alloc_amount, b),
        StepLabel::AllocThreadQuota1g { alloc_amount } => alloc_thread_quota_1g_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, alloc_amount, b),
        StepLabel::ReturnQuota4k { return_amount } => return_quota_4k_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, return_amount, b),
        StepLabel::ReturnThreadQuota4k { return_amount } => return_thread_quota_4k_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, return_amount, b),
        StepLabel::ReturnQuota2m { return_amount } => return_quota_2m_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, return_amount, b),
        StepLabel::ReturnThreadQuota2m { return_amount } => return_thread_quota_2m_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, return_amount, b),
        StepLabel::ReturnQuota1g { return_amount } => return_quota_1g_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, return_amount, b),
        StepLabel::ReturnThreadQuota1g { return_amount } => return_thread_quota_1g_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, return_amount, b),
        StepLabel::Merge2m => merge_2m_steps_from_equal_views_and_held_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Split2m => split_2m_steps_from_equal_views_and_held_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Schedule { flushed_pcid } => schedule_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, flushed_pcid, b),
        StepLabel::RebalancePull => rebalance_pull_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::OrphanPull { cursor } => orphan_pull_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, cursor, b),
        StepLabel::CpuOfflineRequest { target } => cpu_offline_request_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, target, b),
        StepLabel::CpuOfflineCheckHold => cpu_offline_check_hold_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::CpuOfflineCheck { flushed_default_pcid } => cpu_offline_check_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, flushed_default_pcid, b),
        StepLabel::CpuOfflineCheckRelease => cpu_offline_check_release_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::CpuOnline { target } => cpu_online_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, target, b),
        StepLabel::CpuOfflineRequestChild { target } => cpu_offline_request_child_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, target, b),
        StepLabel::CpuOnlineChild { target } => cpu_online_child_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, target, b),
        StepLabel::PciAttach { bus, device, function } => pci_attach_dma_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, bus, device, function, b),
        StepLabel::PciClaim { bus, device, function } => pci_claim_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, bus, device, function, b),
        StepLabel::MapPciBar4kEnter { bar_slot, page_index, va } => map_pci_bar_4k_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, bar_slot, page_index, va, b),
        StepLabel::MapPciBar4kDirectory => map_pci_bar_4k_directory_steps_from_equal_views_and_directory_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::MapPciBar4kExit { bar_slot, page_index } => map_pci_bar_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, bar_slot, page_index, b),
        StepLabel::MapPciBar2mEnter { bar_slot, chunk_index, va } => map_pci_bar_2m_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, bar_slot, chunk_index, va, b),
        StepLabel::MapPciBar2mDirectory => map_pci_bar_2m_directory_steps_from_equal_views_and_directory_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::MapPciBar2mFlush => map_pci_bar_2m_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::MapPciBar2mFlushed => map_pci_bar_2m_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::MapPciBar2mL1Reclaim => map_pci_bar_2m_l1_reclaim_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::MapPciBar2mExit { bar_slot, chunk_index } => map_pci_bar_2m_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, bar_slot, chunk_index, b),
        StepLabel::UnmapPciBar4kHide { va } => unmap_pci_bar_4k_hide_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, va, b),
        StepLabel::UnmapPciBar4kFlush => unmap_pci_bar_4k_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapPciBar4kFlushed => unmap_pci_bar_4k_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapPciBar4kExit { pci_function } => unmap_pci_bar_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, pci_function, b),
        StepLabel::UnmapPciBar2mHide { va } => unmap_pci_bar_2m_hide_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, va, b),
        StepLabel::UnmapPciBar2mFlush => unmap_pci_bar_2m_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapPciBar2mFlushed => unmap_pci_bar_2m_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapPciBar2mExit { pci_function } => unmap_pci_bar_2m_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, pci_function, b),
        StepLabel::NewThreadEnter { regs, uses_fp, endpoint_index } => new_thread_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, regs, uses_fp, endpoint_index, b),
        StepLabel::NewThreadFinish => new_thread_finish_steps_from_equal_views_and_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::NewEndpointEnter { slot } => new_endpoint_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, slot, b),
        StepLabel::NewEndpointFinish => new_endpoint_finish_steps_from_equal_views_and_endpoint_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::NewProcessEnter { range, regs, uses_fp, endpoint_index, with_iommu } => new_process_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range, regs, uses_fp, endpoint_index, with_iommu, b),
        StepLabel::NewProcessSharePcidEnter { range, regs, uses_fp } => new_process_share_pcid_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range, regs, uses_fp, b),
        StepLabel::NewProcessPublish => new_process_publish_steps_from_equal_views_and_process_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::NewProcessFinish => new_process_finish_steps_from_equal_views_and_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::NewContainerEnter { range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index } => new_container_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range, funding, process_quota, transfer_cpu, regs, uses_fp, endpoint_index, b),
        StepLabel::NewContainerPublish => new_container_publish_steps_from_equal_views_and_container_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::NewContainerFinish => new_container_finish_steps_from_equal_views_and_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::NewContainerChildRelease => new_container_child_release_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Share4kDirectory => share_4k_directory_steps_from_equal_views_and_directory_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::Share4kLeaf => share_4k_leaf_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IpcBlock { channel_index, waiting_state, payload, flushed_default_pcid } => ipc_block_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, waiting_state, payload, flushed_default_pcid, b),
        StepLabel::IpcRendezvous { channel_index, waiting_state, payload } => ipc_rendezvous_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, waiting_state, payload, b),
        StepLabel::IpcCallHandoff { channel_index, in_interrupt, flushed_pcid } => ipc_call_handoff_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, in_interrupt, flushed_pcid, b),
        StepLabel::IpcAcceptCall { channel_index } => ipc_accept_call_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, b),
        StepLabel::IpcReplyHandoff { channel_index, flushed_pcid } => ipc_reply_handoff_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, flushed_pcid, b),
        StepLabel::IpcReplyDanglingCallerLocked => ipc_reply_dangling_caller_locked_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IpcReplyDanglingCallerFreed => ipc_reply_dangling_caller_freed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IpcReplyWake { payload } => ipc_reply_wake_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, payload, b),
        StepLabel::SetPager { pager_endpoint } => set_pager_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, pager_endpoint, b),
        StepLabel::ShareCaller4kHold { source_range, target_range } => share_caller_4k_hold_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, source_range, target_range, b),
        StepLabel::ShareCaller4kEnter { source_range, target_range, phase } => share_caller_4k_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, source_range, target_range, phase, b),
        StepLabel::ShareCaller4kDowngrade => share_caller_4k_downgrade_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ShareCaller4kExit => share_caller_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ShareCaller4kRelease => share_caller_4k_release_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapCaller4kEnter { range } => unmap_caller_4k_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, range, b),
        StepLabel::UnmapCaller4kLeaf => unmap_caller_4k_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapCaller4kTlbFlush => unmap_caller_4k_tlb_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapCaller4kTlbVaFlush => unmap_caller_4k_tlb_va_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapCaller4kFlushed => unmap_caller_4k_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapCaller4kRefund => unmap_caller_4k_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::UnmapCaller4kExit => unmap_caller_4k_exit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IpcEndpointTransit { channel_index, waiting_state, payload_index } => ipc_endpoint_transit_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, waiting_state, payload_index, b),
        StepLabel::IpcEndpointFinish => ipc_endpoint_finish_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IpcPagesEnter { channel_index, waiting_state, range } => ipc_pages_enter_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, waiting_state, range, b),
        StepLabel::IpcPagesLockTables { channel_index, tables } => ipc_pages_lock_tables_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, tables, b),
        StepLabel::IpcPagesCheck { channel_index } => ipc_pages_check_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, b),
        StepLabel::IpcPagesDowngrade => ipc_pages_downgrade_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IpcPagesUnlockTables => ipc_pages_unlock_tables_steps_from_equal_views_and_peer_objects_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::IpcPagesFinish { channel_index } => ipc_pages_finish_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, channel_index, b),
        StepLabel::KillContainerEnter { child_index } => kill_container_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, child_index, b),
        StepLabel::KillContainerMarkChild => kill_container_mark_child_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerMarkRoot => kill_container_mark_root_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerRetireRoot => kill_container_retire_root_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerCpus => kill_container_cpus_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerMoveCpu => kill_container_move_cpu_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerPages => kill_container_pages_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerMovePage { size } => kill_container_move_page_steps_from_equal_views_and_pages_implies_equal_views(u1, n1, u2, n2, cpu_id, size, b),
        StepLabel::KillContainerRetireStage => kill_container_retire_stage_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerRetire => kill_container_retire_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillContainerFinish => kill_container_finish_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessEnter { child_index } => kill_process_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, child_index, b),
        StepLabel::KillProcessMarkChild => kill_process_mark_child_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDangling => kill_process_dangling_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessMarkThread => kill_process_mark_thread_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDequeueScheduled => kill_process_dequeue_scheduled_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDequeueEndpoint => kill_process_dequeue_endpoint_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessMarkCpu => kill_process_mark_cpu_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessCpuToIdle => kill_process_cpu_to_idle_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessUnlink => kill_process_unlink_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDescriptorDropped => kill_process_descriptor_dropped_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessCallerWoken => kill_process_caller_woken_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDeadCallerLocked => kill_process_dead_caller_locked_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDeadCallerFreed => kill_process_dead_caller_freed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessWaitingDescriptorDropped => kill_process_waiting_descriptor_dropped_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessWaitingEndpointReleased => kill_process_waiting_endpoint_released_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessWaitingEndpointReleasedToKiller => kill_process_waiting_endpoint_released_to_killer_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDanglingCallerWoken => kill_process_dangling_caller_woken_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDanglingCallerFreed => kill_process_dangling_caller_freed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessLockDeadCaller => kill_process_lock_dead_caller_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDanglingReclaimed => kill_process_dangling_reclaimed_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessEndpointReleased => kill_process_endpoint_released_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessDanglingReclaimedToKiller =>
            kill_process_dangling_reclaimed_to_killer_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessEndpointReleasedToKiller =>
            kill_process_endpoint_released_to_killer_steps_from_equal_views_and_reclaimed_thread_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessLockTable => kill_process_lock_table_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessTableHidden => kill_process_table_hidden_steps_from_equal_views_and_hiding_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessTlbCleared => kill_process_tlb_cleared_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessFlushed => kill_process_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessUnownFunctions => kill_process_unown_functions_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessIommuLeaf => kill_process_iommu_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessRefund => kill_process_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessQuota => kill_process_quota_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessUnlockTable => kill_process_unlock_table_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessZombify => kill_process_zombify_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessZombieVictim => kill_process_zombie_victim_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessZombieRetire => kill_process_zombie_retire_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessRetire => kill_process_retire_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::KillProcessFinish => kill_process_finish_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitEnter => thread_exit_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitEnterHeld => thread_exit_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitDanglingCallerLocked => thread_exit_dangling_caller_locked_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitDrop => thread_exit_drop_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitRelease => thread_exit_release_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitLockTable => thread_exit_lock_table_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitTableHidden => thread_exit_table_hidden_steps_from_equal_views_and_change_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitTlbFlush => thread_exit_tlb_flush_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitFlushed => thread_exit_flushed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitUnown => thread_exit_unown_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitIommuLeaf => thread_exit_iommu_leaf_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitRefund => thread_exit_refund_steps_from_equal_views_and_quotas_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitQuota => thread_exit_quota_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitUnlockTable => thread_exit_unlock_table_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitFinish => thread_exit_finish_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::ThreadExitZombie => thread_exit_zombie_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::TrapEnter => trap_enter_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::TrapReturn => trap_return_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::TrapDivert => trap_divert_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
        StepLabel::RegsChanged { regs } => regs_changed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, regs, b),
        StepLabel::FpRegsChanged { fp } => fp_regs_changed_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, fp, b),
        StepLabel::TrapReturnValuesWritten { rax, rdx, rsi } => trap_return_values_written_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, rax, rdx, rsi, b),
        StepLabel::CpuTlbFilled { cpu_id: filled_cpu, pcid, added } => cpu_tlb_filled_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, filled_cpu, pcid, added, b),
        StepLabel::IommuTlbFilled { did, added } => iommu_tlb_filled_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, did, added, b),
        StepLabel::IommuContextCacheFilled => iommu_context_cache_filled_steps_from_equal_views_implies_equal_views(u1, n1, u2, n2, cpu_id, b),
    }
}

/// The induction of `two_runs_with_equal_domain_steps_implies_equal_domain_views`: the views of `b` at the starts of the
/// `k`-th segments of the two runs are equal.
pub proof fn two_runs_with_equal_domain_steps_implies_equal_segment_start_views(
    us1: Seq<KernelU>, labels1: Seq<StepLabel>, cpus1: Seq<CpuId>, steppers1: Seq<RwLockContainerPtr>, domains1: Set<RwLockContainerPtr>, bsteps1: Seq<int>, c1: RwLockContainerPtr,
    us2: Seq<KernelU>, labels2: Seq<StepLabel>, cpus2: Seq<CpuId>, steppers2: Seq<RwLockContainerPtr>, domains2: Set<RwLockContainerPtr>, bsteps2: Seq<int>, c2: RwLockContainerPtr,
    b: RwLockContainerPtr, k: int)
    requires
        isolated_domains_trace(us1, labels1, cpus1, steppers1, domains1), domains1.contains(b), domains1.contains(c1), c1 != b,
        domain_steps_listed(steppers1, b, bsteps1),
        isolated_domains_trace(us2, labels2, cpus2, steppers2, domains2), domains2.contains(b), domains2.contains(c2), c2 != b,
        domain_steps_listed(steppers2, b, bsteps2),
        bsteps1.len() == bsteps2.len(),
        domain_view(us1[0], b) =~~= domain_view(us2[0], b),
        forall|s: int| #![trigger bsteps1[s], bsteps2[s]] 0 <= s < bsteps1.len() ==> {
            let i = bsteps1[s];
            let j = bsteps2[s];
            &&& labels1[i] == labels2[j]
            &&& cpus1[i] == cpus2[j]
            &&& step_choice(labels1[i], us1[i], us1[i + 1], cpus1[i], b) == step_choice(labels2[j], us2[j], us2[j + 1], cpus2[j], b)
            &&& peer_objects_agree(labels1[i], us1[i], us2[j], cpus1[i])
        },
        0 <= k <= bsteps1.len(),
    ensures domain_view(us1[segment_lo(bsteps1, k)], b) =~~= domain_view(us2[segment_lo(bsteps2, k)], b),
    decreases k,
{
    if k > 0 {
        let s = k - 1;
        let (i, j) = (bsteps1[s], bsteps2[s]);
        two_runs_with_equal_domain_steps_implies_equal_segment_start_views(us1, labels1, cpus1, steppers1, domains1, bsteps1, c1, us2, labels2, cpus2, steppers2, domains2, bsteps2, c2, b, s);
        pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged(us1, labels1, cpus1, steppers1, domains1, b, segment_lo(bsteps1, s), i);
        pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged(us2, labels2, cpus2, steppers2, domains2, b, segment_lo(bsteps2, s), j);
        assert(isolated(us1[i], b, c1) && isolated(us2[j], b, c2));
        labeled_steps_from_equal_views_implies_equal_views(labels1[i], us1[i], us1[i + 1], us2[j], us2[j + 1], cpus1[i], b);
    }
}

/// Two runs, each a trace of pairwise isolated domains `domains1` and `domains2` that contain `b` and another domain `c1` and
/// `c2` (the hypotheses of `pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged`, honest peers included), start
/// with the same view of `b`. `bsteps1` and `bsteps2` list the steps of `b` in each run; the `s`-th steps of `b` carry the same
/// label and cpu, make the same open choice (`step_choice`: the allocator's fresh pointers and frames and the outcomes the
/// user-level specifications leave open), and read equal objects outside `b` (`peer_objects_agree`). The other domains may
/// differ between the runs and take any steps. Then at every state `i` of the first run and `j` of the second between the same
/// two steps of `b` (the `k`-th segment) the views of `b` are equal; with `k == bsteps1.len()`, `i == labels1.len()` and
/// `j == labels2.len()` the final views are equal.
pub proof fn two_runs_with_equal_domain_steps_implies_equal_domain_views(
    us1: Seq<KernelU>, labels1: Seq<StepLabel>, cpus1: Seq<CpuId>, steppers1: Seq<RwLockContainerPtr>, domains1: Set<RwLockContainerPtr>, bsteps1: Seq<int>, c1: RwLockContainerPtr,
    us2: Seq<KernelU>, labels2: Seq<StepLabel>, cpus2: Seq<CpuId>, steppers2: Seq<RwLockContainerPtr>, domains2: Set<RwLockContainerPtr>, bsteps2: Seq<int>, c2: RwLockContainerPtr,
    b: RwLockContainerPtr, k: int, i: int, j: int)
    requires
        isolated_domains_trace(us1, labels1, cpus1, steppers1, domains1), domains1.contains(b), domains1.contains(c1), c1 != b,
        domain_steps_listed(steppers1, b, bsteps1),
        isolated_domains_trace(us2, labels2, cpus2, steppers2, domains2), domains2.contains(b), domains2.contains(c2), c2 != b,
        domain_steps_listed(steppers2, b, bsteps2),
        bsteps1.len() == bsteps2.len(),
        domain_view(us1[0], b) =~~= domain_view(us2[0], b),
        forall|s: int| #![trigger bsteps1[s], bsteps2[s]] 0 <= s < bsteps1.len() ==> {
            let i = bsteps1[s];
            let j = bsteps2[s];
            &&& labels1[i] == labels2[j]
            &&& cpus1[i] == cpus2[j]
            &&& step_choice(labels1[i], us1[i], us1[i + 1], cpus1[i], b) == step_choice(labels2[j], us2[j], us2[j + 1], cpus2[j], b)
            &&& peer_objects_agree(labels1[i], us1[i], us2[j], cpus1[i])
        },
        0 <= k <= bsteps1.len(),
        segment_lo(bsteps1, k) <= i <= segment_hi(bsteps1, labels1.len() as int, k),
        segment_lo(bsteps2, k) <= j <= segment_hi(bsteps2, labels2.len() as int, k),
    ensures domain_view(us1[i], b) =~~= domain_view(us2[j], b),
{
    two_runs_with_equal_domain_steps_implies_equal_segment_start_views(us1, labels1, cpus1, steppers1, domains1, bsteps1, c1, us2, labels2, cpus2, steppers2, domains2, bsteps2, c2, b, k);
    pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged(us1, labels1, cpus1, steppers1, domains1, b, segment_lo(bsteps1, k), i);
    pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged(us2, labels2, cpus2, steppers2, domains2, b, segment_lo(bsteps2, k), j);
}
} // verus!
