//! A kernel step of a cpu of a domain changes the TLBs, mode, or current process of no other cpu outside that domain unless
//! that cpu is inside a kernel step or off, proved per label family from the step specifications. Hence such a step drains
//! no buffer holding stores of a cpu outside the domain but its own (`remote_cpu_views_within_domain_implies_drains_within_domain`).
use vstd::prelude::*;
use crate::*;
use crate::iotlb_steps::kill_process_waiting_descriptor_step_implies_frame;
use crate::pcid::*;
use crate::invariant::*;
use crate::ni::*;
use veriflat_noninterference::{in_domain, steps_in_domain};
use veriflat_syscall_merge_2m::syscall_merge_2m::syscall_merge_2m_spec::*;
use veriflat_syscall_split_2m::syscall_split_2m::syscall_split_2m_spec::*;
use veriflat_noninterference::{ni_alloc_quota::*, ni_cpu_hotplug::*, ni_ipc::*, ni_mmap_4k::*, ni_mmap_2m::*, ni_unmap_2m::*, ni_mmap_1g::*, ni_unmap_1g::*, ni_new_container::*, ni_new_endpoint::*,
    ni_new_process::*, ni_new_thread::*, ni_pci::*, ni_pci_bar::*, ni_rebalance::*, ni_schedule::*, ni_share_4k::*, ni_unmap_4k::*, ni_iommu_map_4k::*, ni_iommu_unmap_4k::*, ni_kill_container::*,
    ni_kill_process::*, ni_thread_exit::*, ni_trap::*, ni_env::*};
use veriflat_map_4k::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_offline_check_spec::*, syscall_cpu_hotplug_spec::*};
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;
use veriflat_syscall_iommu_unmap_4k::syscall_iommu_unmap_4k::syscall_iommu_unmap_4k_spec::*;
use veriflat_syscall_kill_process::{syscall_kill_container::syscall_kill_container_spec::*, syscall_kill_process::syscall_kill_process_spec::*};
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_call_spec::*, syscall_ipc_reply_spec::*, syscall_ipc_set_pager_spec::*, syscall_ipc_share_caller_4k_spec::*, syscall_ipc_spec::*,
    syscall_ipc_unmap_caller_4k_spec::*};
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::*;
use veriflat_syscall_unmap_2m::syscall_unmap_2m::syscall_unmap_2m_spec::*;
use veriflat_map_4k::map_4k::mmap_1g_install_directory_spec::*;
use veriflat_syscall_mmap_1g::syscall_mmap_1g::syscall_mmap_1g_spec::*;
use veriflat_syscall_unmap_1g::syscall_unmap_1g::syscall_unmap_1g_spec::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use veriflat_syscall_new_process::{syscall_new_process::syscall_new_process_spec::*, syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*};
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;

verus! {
/// Every cpu other than `d` whose TLBs, mode, or current process the step from `u` to `u2` changes is inside a kernel step or
/// off in `u`, or is a cpu of the domain rooted at `x`.
pub open spec fn remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr) -> bool {
    forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != d && !cpu_view_kept(u, u2, c)
        ==> u.cpu_arr[c as int].op is InStep || u.cpu_arr[c as int].op is Off || in_domain(u, x, u.cpu_arr[c as int].owning_ctn)
}

/// A step that changes no cpu and no TLB changes the view of no cpu.
pub proof fn cpus_kept_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires u2.cpu_arr == u.cpu_arr, u2.cpu_tlb == u.cpu_tlb,
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{}

/// A TLB clear keeps every cpu and every TLB key, and a TLB it changes is one of a cpu owned by `ctn`.
pub proof fn cpu_tlb_cleared_implies_changed_key_owned(pre: KernelU, u2: KernelU, pcid: Pcid, ctn: RwLockContainerPtr, key: (CpuId, Pcid))
    requires kernel_u_cpu_tlb_pcid_flushed(pre, u2, pcid, Some(ctn)),
    ensures
        u2.cpu_arr == pre.cpu_arr, pre.cpu_tlb.dom().contains(key) ==> u2.cpu_tlb.dom().contains(key),
        u2.cpu_tlb.dom().contains(key) && !(pre.cpu_tlb.dom().contains(key) && pre.cpu_tlb[key] == u2.cpu_tlb[key]) ==> pre.cpu_arr[key.0 as int].owning_ctn == ctn,
{
    reveal(kernel_u_cpu_tlb_pcid_flushed);
    let changed = u2.cpu_tlb.dom().filter(|key: (CpuId, Pcid)| !pre.cpu_tlb.dom().contains(key) || pre.cpu_tlb[key] != u2.cpu_tlb[key]);
    if u2.cpu_tlb.dom().contains(key) && !(pre.cpu_tlb.dom().contains(key) && pre.cpu_tlb[key] == u2.cpu_tlb[key]) { assert(changed.contains(key)); }
}

/// A TLB clear on a cpu owned by `ctn` keeps the TLBs of every cpu `ctn` does not own.
pub proof fn cpu_tlb_cleared_outside_owner_implies_cpu_tlbs_kept(u: KernelU, pre: KernelU, u2: KernelU, pcid: Pcid, ctn: RwLockContainerPtr, c: CpuId)
    requires kernel_u_cpu_tlb_pcid_flushed(pre, u2, pcid, Some(ctn)), pre.cpu_tlb == u.cpu_tlb, pre.cpu_arr == u.cpu_arr, u.cpu_arr[c as int].owning_ctn != ctn,
    ensures cpu_tlbs_kept(u, u2, c),
{
    assert forall|p: Pcid| #![trigger u2.cpu_tlb.dom().contains((c, p))] #![trigger u.cpu_tlb.dom().contains((c, p))]
        u2.cpu_tlb.dom().contains((c, p)) == u.cpu_tlb.dom().contains((c, p)) && (u.cpu_tlb.dom().contains((c, p)) ==> u2.cpu_tlb[(c, p)] == u.cpu_tlb[(c, p)]) by {
        cpu_tlb_cleared_implies_changed_key_owned(pre, u2, pcid, ctn, (c, p));
    };
}

/// A TLB clear on a cpu owned by `ctn`, a container of the domain rooted at `x`, from a state with the cpus and TLBs of `u`
/// changes the view of no cpu outside `x`.
pub proof fn cpu_tlb_cleared_in_domain_implies_remote_cpu_views_within_domain(u: KernelU, pre: KernelU, u2: KernelU, pcid: Pcid, ctn: RwLockContainerPtr, d: CpuId,
    x: RwLockContainerPtr)
    requires kernel_u_cpu_tlb_pcid_flushed(pre, u2, pcid, Some(ctn)), pre.cpu_arr == u.cpu_arr, pre.cpu_tlb == u.cpu_tlb, in_domain(u, x, ctn),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != d && !cpu_view_kept(u, u2, c)
        implies u.cpu_arr[c as int].op is InStep || u.cpu_arr[c as int].op is Off || in_domain(u, x, u.cpu_arr[c as int].owning_ctn) by {
        cpu_tlb_cleared_implies_changed_key_owned(pre, u2, pcid, ctn, (c, 0));
        if u.cpu_arr[c as int].owning_ctn != ctn { cpu_tlb_cleared_outside_owner_implies_cpu_tlbs_kept(u, pre, u2, pcid, ctn, c); }
    };
}

/// A TLB flush step of the thread on cpu `d` of the domain rooted at `x` changes the view of no cpu outside `x`.
pub proof fn unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires current_process_tlb_flush_step(u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.cpu_arr[d as int].current_thrd is Some,
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let locked = KernelU {
        ctn_mp: u.ctn_mp.insert(thread.owning_ctn,
            ContainerU { cpu_set_lock: u.ctn_mp[thread.owning_ctn].cpu_set_lock.with_reader(d), ..u.ctn_mp[thread.owning_ctn] }),
        ..u
    };
    if u2 == locked { cpus_kept_implies_remote_cpu_views_within_domain(u, u2, d, x); } else {
        cpu_tlb_cleared_in_domain_implies_remote_cpu_views_within_domain(u, locked, u2, u.prc_mp[thread.owning_prc].pcid, thread.owning_ctn, d, x);
    }
}

/// A thread-exit TLB flush step of the thread on cpu `d` of the domain rooted at `x` changes the view of no cpu outside `x`.
pub proof fn thread_exit_tlb_flush_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires current_process_tlb_flush_step(u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.cpu_arr[d as int].current_thrd is Some,
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(current_process_tlb_flush_step); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let locked = KernelU {
        ctn_mp: u.ctn_mp.insert(thread.owning_ctn,
            ContainerU { cpu_set_lock: u.ctn_mp[thread.owning_ctn].cpu_set_lock.with_reader(d), ..u.ctn_mp[thread.owning_ctn] }),
        ..u
    };
    if u2 == locked { cpus_kept_implies_remote_cpu_views_within_domain(u, u2, d, x); } else {
        cpu_tlb_cleared_in_domain_implies_remote_cpu_views_within_domain(u, locked, u2, u.prc_mp[thread.owning_prc].pcid, thread.owning_ctn, d, x);
    }
}

/// A per-address TLB flush step of the thread on cpu `d` of the domain rooted at `x` changes the view of no cpu outside `x`.
pub proof fn unmap_4k_tlb_va_flush_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, va: VAddr, count: usize, stride_2m: bool,
    x: RwLockContainerPtr)
    requires current_process_tlb_va_flush_step(u, u2, d, va, count, stride_2m), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.cpu_arr[d as int].current_thrd is Some,
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(current_process_tlb_va_flush_step); reveal(kernel_u_cpu_tlb_va_flushed); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let locked = KernelU {
        ctn_mp: u.ctn_mp.insert(thread.owning_ctn,
            ContainerU { cpu_set_lock: u.ctn_mp[thread.owning_ctn].cpu_set_lock.with_reader(d), ..u.ctn_mp[thread.owning_ctn] }),
        ..u
    };
    if u2 == locked { cpus_kept_implies_remote_cpu_views_within_domain(u, u2, d, x); } else {
        assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != d && !cpu_view_kept(u, u2, c)
            implies u.cpu_arr[c as int].op is InStep || u.cpu_arr[c as int].op is Off || in_domain(u, x, u.cpu_arr[c as int].owning_ctn) by {
            if !in_domain(u, x, u.cpu_arr[c as int].owning_ctn) {
                assert forall|p: Pcid| #![trigger u2.cpu_tlb.dom().contains((c, p))] #![trigger u.cpu_tlb.dom().contains((c, p))]
                    u2.cpu_tlb.dom().contains((c, p)) == u.cpu_tlb.dom().contains((c, p)) && (u.cpu_tlb.dom().contains((c, p)) ==> u2.cpu_tlb[(c, p)] == u.cpu_tlb[(c, p)]) by {
                    if u2.cpu_tlb.dom().contains((c, p)) && !(u.cpu_tlb.dom().contains((c, p)) && u2.cpu_tlb[(c, p)] == u.cpu_tlb[(c, p)]) { assert(u2.cpu_tlb.dom().contains((c, p))); }
                };
            }
        };
    }
}

/// A caller-unmap TLB flush step of the thread on cpu `d` of the domain rooted at `x` flushes the PCID of the caller's process, but only
/// on cpus of the thread's container, so it changes the view of no cpu outside `x`.
pub proof fn unmap_caller_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires caller_process_tlb_flush_step(u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.cpu_arr[d as int].current_thrd is Some,
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(caller_process_tlb_flush_step); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let locked = KernelU {
        ctn_mp: u.ctn_mp.insert(thread.owning_ctn,
            ContainerU { cpu_set_lock: u.ctn_mp[thread.owning_ctn].cpu_set_lock.with_reader(d), ..u.ctn_mp[thread.owning_ctn] }),
        ..u
    };
    if u2 == locked { cpus_kept_implies_remote_cpu_views_within_domain(u, u2, d, x); } else {
        cpu_tlb_cleared_in_domain_implies_remote_cpu_views_within_domain(u, locked, u2, u.prc_mp[u.thrd_mp[thread.caller->Some_0].owning_prc].pcid, thread.owning_ctn, d, x);
    }
}

/// A caller-unmap per-address TLB flush step of the thread on cpu `d` of the domain rooted at `x` changes only TLBs of cpus of the
/// thread's container, so it changes the view of no cpu outside `x`.
pub proof fn unmap_caller_4k_tlb_va_flush_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, va: VAddr, count: usize, stride_2m: bool,
    x: RwLockContainerPtr)
    requires caller_process_tlb_va_flush_step(u, u2, d, va, count, stride_2m), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.cpu_arr[d as int].current_thrd is Some,
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(caller_process_tlb_va_flush_step); reveal(kernel_u_cpu_tlb_va_flushed); reveal(kernel_u_cpu_ownership_wf);
    let thread = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0];
    let locked = KernelU {
        ctn_mp: u.ctn_mp.insert(thread.owning_ctn,
            ContainerU { cpu_set_lock: u.ctn_mp[thread.owning_ctn].cpu_set_lock.with_reader(d), ..u.ctn_mp[thread.owning_ctn] }),
        ..u
    };
    if u2 == locked { cpus_kept_implies_remote_cpu_views_within_domain(u, u2, d, x); } else {
        assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != d && !cpu_view_kept(u, u2, c)
            implies u.cpu_arr[c as int].op is InStep || u.cpu_arr[c as int].op is Off || in_domain(u, x, u.cpu_arr[c as int].owning_ctn) by {
            if !in_domain(u, x, u.cpu_arr[c as int].owning_ctn) {
                assert forall|p: Pcid| #![trigger u2.cpu_tlb.dom().contains((c, p))] #![trigger u.cpu_tlb.dom().contains((c, p))]
                    u2.cpu_tlb.dom().contains((c, p)) == u.cpu_tlb.dom().contains((c, p)) && (u.cpu_tlb.dom().contains((c, p)) ==> u2.cpu_tlb[(c, p)] == u.cpu_tlb[(c, p)]) by {
                    if u2.cpu_tlb.dom().contains((c, p)) && !(u.cpu_tlb.dom().contains((c, p)) && u2.cpu_tlb[(c, p)] == u.cpu_tlb[(c, p)]) { assert(u2.cpu_tlb.dom().contains((c, p))); }
                };
            }
        };
    }
}

/// Forcing the cpu running the kill victim to idle changes a cpu of the killer's domain: the victim's container lies in it.
pub proof fn kill_process_cpu_to_idle_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x), kill_process_middle_step_pre(u, d), kill_process_kill_running_victim_step(u, u2, d),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kill_process_middle_step_pre); reveal(kill_process_kill_running_victim_step); reveal(kernel_u_cpu_ownership_wf); reveal(kernel_u_process_threads_wf); reveal(kernel_u_running_thread_cpu_wf);
    let owner = u.cpu_arr[d as int].owning_ctn;
    let target = u.prc_mp[kill_process_target(u, d)];
    assert(in_domain(u, x, target.owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        if target.owning_ctn != owner {
            if owner != x { assert(u.ctn_mp[owner].uppertree_seq.contains(x)); }
            assert(u.ctn_mp[target.owning_ctn].uppertree_seq.contains(x));
        }
    };
}

/// The kill TLB clear changes one TLB key, of a cpu inside a kernel step or running the kill target, a process whose container
/// lies in the killer's domain, or empties a key that is not its cpu's current one, which changes no cpu's view.
pub proof fn kill_process_tlb_cleared_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x), kill_process_middle_step_pre(u, d),
        kernel_u_cpu_tlb_pcid_flushed(u, u2, u.prc_mp[kill_process_target(u, d)].pcid, None), kill_process_tlb_flushed_cpus_in_step_or_running(u, u2, kill_process_target(u, d)),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kill_process_middle_step_pre); reveal(kernel_u_cpu_tlb_pcid_flushed); reveal(kill_process_tlb_flushed_cpus_in_step_or_running); reveal(kernel_u_cpu_ownership_wf);
    let owner = u.cpu_arr[d as int].owning_ctn;
    let target = kill_process_target(u, d);
    assert(in_domain(u, x, u.prc_mp[target].owning_ctn)) by {
        reveal(kernel_u_container_tree_wf); reveal(kernel_u_process_ownership_wf);
        let t = u.prc_mp[target].owning_ctn;
        if t != owner {
            if owner != x { assert(u.ctn_mp[owner].uppertree_seq.contains(x)); }
            assert(u.ctn_mp[t].uppertree_seq.contains(x));
        }
    };
    let changed = u2.cpu_tlb.dom().filter(|key: (CpuId, Pcid)| !u.cpu_tlb.dom().contains(key) || u.cpu_tlb[key] != u2.cpu_tlb[key]);
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != d && !cpu_view_kept(u, u2, c)
        implies u.cpu_arr[c as int].op is InStep || u.cpu_arr[c as int].op is Off || in_domain(u, x, u.cpu_arr[c as int].owning_ctn) by {
        if !(u.cpu_arr[c as int].op is InStep) && !in_domain(u, x, u.cpu_arr[c as int].owning_ctn) {
            assert(u.cpu_arr[c as int].current_prc != Some(target));
            if u.cpu_arr[c as int].current_prc is Some {
                let key = (c, u.prc_mp[u.cpu_arr[c as int].current_prc->Some_0].pcid);
                if u2.cpu_tlb.dom().contains(key) && !(u.cpu_tlb.dom().contains(key) && u2.cpu_tlb[key] == u.cpu_tlb[key]) { assert(changed.contains(key)); }
            }
        }
    };
}

/// The cpu `target`, owned by the container of cpu `d` of the domain rooted at `x` or by a child of it, is a cpu of `x`.
pub proof fn target_container_own_or_child_implies_in_domain(u: KernelU, d: CpuId, target: CpuId, x: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x), u.ctn_mp.dom().contains(u.cpu_arr[target as int].owning_ctn),
        ({
            let (t, o) = (u.cpu_arr[target as int].owning_ctn, u.cpu_arr[d as int].owning_ctn);
            t == o || u.ctn_mp[t].parent == Some(o)
        }),
    ensures in_domain(u, x, u.cpu_arr[target as int].owning_ctn),
{
    reveal(kernel_u_container_tree_wf);
    let (t, o) = (u.cpu_arr[target as int].owning_ctn, u.cpu_arr[d as int].owning_ctn);
    if t != o {
        assert(u.ctn_mp[t].uppertree_seq.contains(o));
        if o != x { assert(u.ctn_mp[x].subtree_set.contains(o)); assert(u.ctn_mp[o].uppertree_seq.contains(x)); assert(u.ctn_mp[t].uppertree_seq.contains(x)); }
        assert(u.ctn_mp[x].subtree_set.contains(t));
    }
}

/// Moving a cpu of a killed container to the killer's container changes only that cpu's owner.
pub proof fn kill_container_move_cpu_step_implies_remote_cpu_views_within_domain(u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires kill_container_move_cpu_step(u, u2, d),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kill_container_move_cpu_step);
    let moved = Set::range(0usize, NUM_CPUS).filter(|i: CpuId| u.cpu_arr[i as int] != u2.cpu_arr[i as int]);
    assert forall|c: CpuId| #![trigger u.cpu_arr[c as int]] index_valid(NUM_CPUS, c) && c != d && !cpu_view_kept(u, u2, c)
        implies u.cpu_arr[c as int].op is InStep || u.cpu_arr[c as int].op is Off || in_domain(u, x, u.cpu_arr[c as int].owning_ctn) by {
        if u.cpu_arr[c as int] != u2.cpu_arr[c as int] { assert(moved.contains(c)); }
    };
}

/// A killed-thread reclaim step changes no cpu and no TLB.
pub proof fn killed_thread_reclaim_implies_cpus_kept(u: KernelU, u2: KernelU, d: CpuId, ctn: RwLockContainerPtr)
    requires kernel_u_killed_thread_reclaim_within_container(u, u2, d, ctn),
    ensures u2.cpu_arr == u.cpu_arr, u2.cpu_tlb == u.cpu_tlb,
{
    reveal(kernel_u_killed_thread_reclaim_within_container); reveal(kernel_u_killed_thread_reclaim_step);
    reveal(kernel_u_killed_thread_descriptor_dropped); reveal(kernel_u_killed_thread_caller_woken); reveal(kernel_u_killed_thread_dead_caller_locked); reveal(kernel_u_killed_thread_dead_caller_freed); reveal(kernel_u_dangling_thread_reclaimed);
    reveal(kernel_u_killed_thread_last_descriptor_released); reveal(kernel_u_endpoint_released); reveal(kernel_u_dangling_thread_reclaimed_refunding_killer_process);
    reveal(kernel_u_killed_thread_last_descriptor_released_refunding_killer_process); reveal(kernel_u_endpoint_released_refunding_killer_process);
    if kernel_u_killed_thread_descriptor_dropped(u, u2, d) {
        let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != u.thrd_mp[t]);
        let t = changed.choose();
        assert(changed.contains(t));
        let thread = u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert(dropped.contains(dropped.choose()));
    } else if kernel_u_killed_thread_last_descriptor_released(u, u2, d) || kernel_u_killed_thread_last_descriptor_released_refunding_killer_process(u, u2, d) {
        let changed = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u2.thrd_mp[t] != u.thrd_mp[t]);
        let t = changed.choose();
        assert(changed.contains(t));
        let thread = u.thrd_mp[t];
        let dropped = Set::<int>::range(0, MAX_NUM_ENDPOINT_DESCRIPTORS as int).filter(|j: int| u2.thrd_mp[t].edp_descriptors[j] != thread.edp_descriptors[j]);
        assert(dropped.contains(dropped.choose()));
    } else if kernel_u_killed_thread_caller_woken(u, u2, d) {
        let woken = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u.thrd_mp[t].state is WAITING_REPLY && u2.thrd_mp[t].state is SCHEDULED);
        assert(woken.contains(woken.choose()));
    } else if kernel_u_killed_thread_dead_caller_locked(u, u2, d) {
        let locked = u.thrd_mp.dom().filter(|t: RwLockThreadPtr| u.thrd_mp[t].lock_state is Unlocked && u2.thrd_mp.dom().contains(t)
            && u2.thrd_mp[t].lock_state == (LockStateU::WriteLocked { writer: d }));
        assert(locked.contains(locked.choose()));
    } else {
        let removed = u.thrd_mp.dom().difference(u2.thrd_mp.dom());
        assert(removed.contains(removed.choose()));
    }
}
/// A step of the `map_4k` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn map_4k_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires map_4k_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::Mmap4kHold { .. } => { reveal(mmap_hold_step); },
        StepLabel::Mmap4kEnter { .. } => { reveal(mmap_4k_enter_step); },
        StepLabel::Map4kDirectory => { reveal(mmap_4k_directory_step); },
        StepLabel::Mmap4kDowngrade => { reveal(mmap_4k_downgrade_step); },
        StepLabel::Mmap4kLeaf => { reveal(mmap_4k_leaf_step); },
        StepLabel::Mmap4kExit => { reveal(mmap_4k_exit_step); },
        StepLabel::Mmap4kRelease => { reveal(mmap_release_step); },
        StepLabel::Unmap4kEnter { .. } => { reveal(unmap_4k_enter_step); },
        StepLabel::Unmap4kLeaf => { reveal(unmap_4k_leaf_step); },
        StepLabel::Unmap4kTlbFlush => { reveal(unmap_4k_flush_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::Unmap4kTlbVaFlush => {
            let range = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap4k_range;
            reveal(unmap_4k_flush_step_pre); unmap_4k_tlb_va_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, range.start, range.len, false, x);
        },
        StepLabel::Unmap4kFlushed => { reveal(unmap_4k_record_flush_step); },
        StepLabel::Unmap4kRefund => { reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step); },
        StepLabel::Unmap4kExit => { reveal(unmap_4k_exit_step); },
        _ => {},
    }
}

/// A step of the `map_2m` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn map_2m_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires map_2m_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::Mmap2mHold { .. } => { reveal(mmap_hold_step); },
        StepLabel::Mmap2mEnter { .. } => { reveal(mmap_2m_enter_step); },
        StepLabel::Map2mDirectory => { reveal(mmap_2m_directory_step); },
        StepLabel::Mmap2mDowngrade => { reveal(mmap_2m_downgrade_step); },
        StepLabel::Mmap2mFlush => { reveal(mmap_2m_flush_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::Mmap2mFlushed => { reveal(mmap_2m_record_flush_step); },
        StepLabel::Mmap2mL1Reclaim => { reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap2mLeaf => { reveal(mmap_2m_leaf_step); },
        StepLabel::Mmap2mExit => { reveal(mmap_2m_exit_step); },
        StepLabel::Mmap2mRelease => { reveal(mmap_release_step); },
        StepLabel::Unmap2mEnter { .. } => { reveal(unmap_2m_enter_step); },
        StepLabel::Unmap2mLeaf => { reveal(unmap_2m_leaf_step); },
        StepLabel::Unmap2mTlbFlush => { reveal(unmap_2m_flush_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::Unmap2mTlbVaFlush => {
            let range = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress->Some_0->Unmap2m_range;
            reveal(unmap_2m_flush_step_pre); unmap_4k_tlb_va_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, range.start, range.len, true, x);
        },
        StepLabel::Unmap2mFlushed => { reveal(unmap_2m_record_flush_step); },
        StepLabel::Unmap2mRefund => { reveal(kernel_u_container_quota_2m_increased); reveal(unmap_2m_refund_step); },
        StepLabel::Unmap2mExit => { reveal(unmap_2m_exit_step); },
        _ => {},
    }
}

/// A step of the `map_1g` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn map_1g_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires map_1g_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::Mmap1gEnter { .. } => { reveal(mmap_1g_enter_step); },
        StepLabel::Mmap1gHide => { reveal(mmap_1g_hide_step); },
        StepLabel::Mmap1gFlush => { reveal(mmap_1g_flush_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::Mmap1gFlushed => { reveal(mmap_1g_record_flush_step); },
        StepLabel::Mmap1gReclaim => { reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::Mmap1gDirectory => { reveal(mmap_1g_directory_step); },
        StepLabel::Mmap1gLeaf => { reveal(mmap_1g_leaf_step); },
        StepLabel::Mmap1gExit => { reveal(mmap_1g_exit_step); },
        StepLabel::Unmap1gEnter { .. } => { reveal(unmap_1g_enter_step); },
        StepLabel::Unmap1gLeaf => { reveal(unmap_1g_leaf_step); },
        StepLabel::Unmap1gTlbFlush => { reveal(unmap_1g_flush_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::Unmap1gFlushed => { reveal(unmap_1g_record_flush_step); },
        StepLabel::Unmap1gRefund => { reveal(kernel_u_container_quota_1g_increased); reveal(unmap_1g_refund_step); },
        StepLabel::Unmap1gExit => { reveal(unmap_1g_exit_step); },
        _ => {},
    }
}

/// A step of the `iommu` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn iommu_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires iommu_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::IommuMap4kEnter { .. } => { reveal(iommu_map_4k_enter_step); },
        StepLabel::IommuMap4kDirectory => { reveal(iommu_map_4k_directory_step); },
        StepLabel::IommuMap4kLeaf => { reveal(iommu_map_4k_leaf_step); },
        StepLabel::IommuMap4kExit => { reveal(iommu_map_4k_exit_step); },
        StepLabel::IommuUnmap4kEnter { .. } => { reveal(iommu_unmap_4k_enter_step); },
        StepLabel::IommuUnmap4kLeaf => { reveal(iommu_unmap_4k_leaf_step); },
        StepLabel::IommuUnmap4kFlush => { reveal(iommu_unmap_4k_flush_step); },
        StepLabel::IommuUnmap4kRefund => { reveal(iommu_unmap_4k_refund_step); reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::IommuUnmap4kExit => { reveal(iommu_unmap_4k_exit_step); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_remote_cpu_views_within_domain` for the labels `AllocQuota4k`, `AllocThreadQuota4k`, `AllocQuota2m`,
/// `AllocThreadQuota2m`, `AllocQuota1g`, `AllocThreadQuota1g`.
proof fn alloc_quota_4k_to_thread_quota_1g_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::AllocQuota4k { .. } => { reveal(kernel_u_container2process_quota_4k_moved); },
        StepLabel::AllocThreadQuota4k { .. } => { reveal(kernel_u_process2thread_quota_4k_moved); },
        StepLabel::AllocQuota2m { .. } => { reveal(kernel_u_container2process_quota_2m_moved); },
        StepLabel::AllocThreadQuota2m { .. } => { reveal(kernel_u_process2thread_quota_2m_moved); },
        StepLabel::AllocQuota1g { .. } => { reveal(kernel_u_container2process_quota_1g_moved); },
        StepLabel::AllocThreadQuota1g { .. } => { reveal(kernel_u_process2thread_quota_1g_moved); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_remote_cpu_views_within_domain` for the labels `ReturnQuota4k`, `ReturnThreadQuota4k`,
/// `ReturnQuota2m`, `ReturnThreadQuota2m`, `ReturnQuota1g`.
proof fn return_quota_4k_to_1g_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnQuota4k { .. } => { reveal(kernel_u_process2container_quota_4k_moved); },
        StepLabel::ReturnThreadQuota4k { .. } => { reveal(kernel_u_thread2process_quota_4k_moved); },
        StepLabel::ReturnQuota2m { .. } => { reveal(kernel_u_process2container_quota_2m_moved); },
        StepLabel::ReturnThreadQuota2m { .. } => { reveal(kernel_u_thread2process_quota_2m_moved); },
        StepLabel::ReturnQuota1g { .. } => { reveal(kernel_u_process2container_quota_1g_moved); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_remote_cpu_views_within_domain` for the labels `ReturnThreadQuota1g`, `Schedule`, `Merge2m`,
/// `Split2m`, `RebalancePull`.
proof fn return_thread_quota_1g_to_rebalance_pull_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::ReturnThreadQuota1g { .. } => { reveal(kernel_u_thread2process_quota_1g_moved); },
        StepLabel::Schedule { .. } => { reveal(kernel_u_context_switch_changed); },
        StepLabel::Merge2m => {  },
        StepLabel::Split2m => {  },
        StepLabel::RebalancePull => { reveal(kernel_u_rebalance_pull_changed); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_remote_cpu_views_within_domain` for the labels `OrphanPull`, `CpuOfflineRequest`,
/// `CpuOfflineCheckHold`, `CpuOfflineCheck`, `CpuOfflineCheckRelease`.
proof fn orphan_pull_to_cpu_offline_check_release_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::OrphanPull { .. } => { reveal(kernel_u_rebalance_orphan_pull_changed); },
        StepLabel::CpuOfflineRequest { .. } => { reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOfflineCheckHold => { reveal(cpu_offline_check_hold_step); },
        StepLabel::CpuOfflineCheck { .. } => { reveal(kernel_u_cpu_went_off); },
        StepLabel::CpuOfflineCheckRelease => { reveal(cpu_offline_check_release_step); },
        _ => {},
    }
}

/// `quota_cpu_step_implies_remote_cpu_views_within_domain` for the labels `CpuOnline`, `CpuOfflineRequestChild`,
/// `CpuOnlineChild`, `PciAttach`, `PciClaim`.
proof fn cpu_online_to_pci_claim_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is CpuOnline || l is CpuOfflineRequestChild || l is CpuOnlineChild || l is PciAttach || l is PciClaim,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::syscall_cpu_offline_check_spec::cpu_offline_check_go_off_step);
    match l {
        StepLabel::CpuOnline { target } => { reveal(kernel_u_cpu_online_changed); target_container_own_or_child_implies_in_domain(u, d, target, x); },
        StepLabel::CpuOfflineRequestChild { .. } => { reveal(kernel_u_cpu_offline_request_changed); },
        StepLabel::CpuOnlineChild { target } => { reveal(kernel_u_cpu_online_changed); target_container_own_or_child_implies_in_domain(u, d, target, x); },
        StepLabel::PciAttach { .. } => { reveal(kernel_u_pci_attach_dma_changed); },
        StepLabel::PciClaim { .. } => { reveal(kernel_u_pci_claim_changed); },
        _ => {},
    }
}

/// A step of the `quota_cpu` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn quota_cpu_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires quota_cpu_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is AllocQuota4k || l is AllocThreadQuota4k || l is AllocQuota2m || l is AllocThreadQuota2m || l is AllocQuota1g || l is AllocThreadQuota1g {
        alloc_quota_4k_to_thread_quota_1g_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is ReturnQuota4k || l is ReturnThreadQuota4k || l is ReturnQuota2m || l is ReturnThreadQuota2m || l is ReturnQuota1g {
        return_quota_4k_to_1g_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is ReturnThreadQuota1g || l is Schedule || l is Merge2m || l is Split2m || l is RebalancePull {
        return_thread_quota_1g_to_rebalance_pull_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is OrphanPull || l is CpuOfflineRequest || l is CpuOfflineCheckHold || l is CpuOfflineCheck || l is CpuOfflineCheckRelease {
        orphan_pull_to_cpu_offline_check_release_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        cpu_online_to_pci_claim_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// `pci_bar_step_implies_remote_cpu_views_within_domain` for the labels `MapPciBar4kEnter`, `MapPciBar4kDirectory`,
/// `MapPciBar4kExit`, `MapPciBar2mEnter`, `MapPciBar2mDirectory`, `MapPciBar2mFlush`.
proof fn map_pci_bar_4k_enter_to_2m_flush_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit || l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::MapPciBar4kEnter { .. } => { reveal(map_pci_bar_4k_enter_step); },
        StepLabel::MapPciBar4kDirectory => { reveal(map_pci_bar_4k_directory_step); },
        StepLabel::MapPciBar4kExit { .. } => { reveal(map_pci_bar_4k_exit_step); },
        StepLabel::MapPciBar2mEnter { .. } => { reveal(map_pci_bar_2m_enter_step); },
        StepLabel::MapPciBar2mDirectory => { reveal(map_pci_bar_2m_directory_step); },
        StepLabel::MapPciBar2mFlush => { reveal(map_pci_bar_2m_l1_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        _ => {},
    }
}

/// `pci_bar_step_implies_remote_cpu_views_within_domain` for the labels `MapPciBar2mFlushed`, `MapPciBar2mL1Reclaim`,
/// `MapPciBar2mExit`, `UnmapPciBar4kHide`, `UnmapPciBar4kFlush`, `UnmapPciBar4kFlushed`.
proof fn map_pci_bar_2m_flushed_to_unmap_pci_bar_4k_flushed_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is MapPciBar2mFlushed || l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit || l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::MapPciBar2mFlushed => { reveal(map_pci_bar_2m_record_flush_step); },
        StepLabel::MapPciBar2mL1Reclaim => { reveal(kernel_u_container_quota_4k_increased); },
        StepLabel::MapPciBar2mExit { .. } => { reveal(map_pci_bar_2m_exit_step); },
        StepLabel::UnmapPciBar4kHide { .. } => { reveal(unmap_pci_bar_4k_hide_step); },
        StepLabel::UnmapPciBar4kFlush => { reveal(unmap_pci_bar_4k_flush_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::UnmapPciBar4kFlushed => { reveal(unmap_pci_bar_4k_record_flush_step); },
        _ => {},
    }
}

/// `pci_bar_step_implies_remote_cpu_views_within_domain` for the labels `UnmapPciBar4kExit`, `UnmapPciBar2mHide`,
/// `UnmapPciBar2mFlush`, `UnmapPciBar2mFlushed`, `UnmapPciBar2mExit`.
proof fn unmap_pci_bar_4k_exit_to_2m_exit_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is UnmapPciBar4kExit || l is UnmapPciBar2mHide || l is UnmapPciBar2mFlush || l is UnmapPciBar2mFlushed || l is UnmapPciBar2mExit,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::UnmapPciBar4kExit { .. } => { reveal(unmap_pci_bar_4k_exit_step); },
        StepLabel::UnmapPciBar2mHide { .. } => { reveal(unmap_pci_bar_2m_hide_step); },
        StepLabel::UnmapPciBar2mFlush => { reveal(unmap_pci_bar_2m_flush_step_pre); unmap_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::UnmapPciBar2mFlushed => { reveal(unmap_pci_bar_2m_record_flush_step); },
        StepLabel::UnmapPciBar2mExit { .. } => { reveal(unmap_pci_bar_2m_exit_step); },
        _ => {},
    }
}

/// A step of the `pci_bar` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn pci_bar_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires pci_bar_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is MapPciBar4kEnter || l is MapPciBar4kDirectory || l is MapPciBar4kExit || l is MapPciBar2mEnter || l is MapPciBar2mDirectory || l is MapPciBar2mFlush {
        map_pci_bar_4k_enter_to_2m_flush_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is MapPciBar2mFlushed || l is MapPciBar2mL1Reclaim || l is MapPciBar2mExit || l is UnmapPciBar4kHide || l is UnmapPciBar4kFlush || l is UnmapPciBar4kFlushed {
        map_pci_bar_2m_flushed_to_unmap_pci_bar_4k_flushed_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        unmap_pci_bar_4k_exit_to_2m_exit_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// `create_step_implies_remote_cpu_views_within_domain` for the labels `NewThreadEnter`, `NewThreadFinish`, `NewEndpointEnter`,
/// `NewEndpointFinish`, `NewProcessEnter`.
proof fn new_thread_enter_to_process_enter_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewThreadEnter { .. } => { reveal(new_thread_enter_step); reveal(new_thread_enter_step_pre); },
        StepLabel::NewThreadFinish => { reveal(kernel_u_new_thread_changed); reveal(new_thread_exit_step); reveal(new_thread_exit_step_pre); },
        StepLabel::NewEndpointEnter { .. } => { reveal(new_endpoint_enter_step); reveal(new_endpoint_enter_step_pre); },
        StepLabel::NewEndpointFinish => { reveal(kernel_u_new_endpoint_changed); reveal(new_endpoint_exit_step); reveal(new_endpoint_exit_step_pre); },
        StepLabel::NewProcessEnter { .. } => { reveal(new_process_enter_step); reveal(new_process_enter_step_pre); },
        _ => {},
    }
}

/// `create_step_implies_remote_cpu_views_within_domain` for the labels `NewProcessSharePcidEnter`, `NewProcessPublish`,
/// `NewProcessFinish`, `NewContainerEnter`.
proof fn new_process_share_pcid_enter_to_container_enter_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewProcessSharePcidEnter { .. } => { reveal(new_process_share_pcid_enter_step); reveal(new_process_share_pcid_enter_step_pre); },
        StepLabel::NewProcessPublish => { reveal(new_process_publish_step); reveal(new_process_publish_step_pre); },
        StepLabel::NewProcessFinish => { reveal(kernel_u_new_thread_changed); reveal(new_process_exit_step); reveal(new_process_exit_step_pre); },
        StepLabel::NewContainerEnter { .. } => { reveal(new_container_enter_step); reveal(new_container_enter_step_pre); },
        _ => {},
    }
}

/// `create_step_implies_remote_cpu_views_within_domain` for the labels `NewContainerPublish`, `NewContainerFinish`,
/// `Share4kDirectory`, `Share4kLeaf`.
proof fn new_container_publish_to_share_4k_leaf_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is NewContainerPublish || l is NewContainerFinish || l is Share4kDirectory || l is Share4kLeaf,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::NewContainerPublish => { reveal(kernel_u_container_root_created); reveal(new_container_publish_step); reveal(new_container_publish_step_pre); },
        StepLabel::NewContainerFinish => { reveal(kernel_u_new_thread_changed); reveal(new_container_exit_step); reveal(new_container_exit_step_pre); },
        StepLabel::Share4kDirectory => { reveal(share_4k_directory_at); reveal(share_4k_directory_step); reveal(share_4k_directory_step_pre); },
        StepLabel::Share4kLeaf => { reveal(share_4k_leaf_at); reveal(share_4k_leaf_step); reveal(share_4k_leaf_step_pre); },
        _ => {},
    }
}

/// A step of the `create` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn create_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires create_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is NewThreadEnter || l is NewThreadFinish || l is NewEndpointEnter || l is NewEndpointFinish || l is NewProcessEnter {
        new_thread_enter_to_process_enter_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is NewProcessSharePcidEnter || l is NewProcessPublish || l is NewProcessFinish || l is NewContainerEnter {
        new_process_share_pcid_enter_to_container_enter_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        new_container_publish_to_share_4k_leaf_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// A reply's lock or free of a dead caller changes the view of no cpu but its own.
pub proof fn ipc_reply_dead_caller_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed, labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is IpcReplyDanglingCallerLocked { reveal(ipc_reply_dangling_caller_locked_step); } else { reveal(ipc_reply_dangling_caller_freed_step); }
}

/// `ipc_step_implies_remote_cpu_views_within_domain` for the handoff steps of `ipc`.
proof fn ipc_handoff_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is IpcBlock || l is IpcRendezvous || l is IpcCallHandoff || l is IpcAcceptCall || l is IpcReplyHandoff,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcBlock { .. } => { reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_block_step); reveal(kernel_u_ipc_block_changed); },
        StepLabel::IpcRendezvous { .. } => { reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_spec::ipc_rendezvous_step); reveal(kernel_u_ipc_rendezvous_changed); },
        StepLabel::IpcCallHandoff { .. } => { reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_call_handoff_step); reveal(kernel_u_ipc_call_handoff_changed); },
        StepLabel::IpcAcceptCall { .. } => { reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_accept_call_step); reveal(kernel_u_ipc_accept_call_changed); },
        StepLabel::IpcReplyHandoff { .. } => { reveal(veriflat_syscall_ipc::syscall_ipc::syscall_ipc_call_spec::ipc_reply_handoff_step); reveal(kernel_u_ipc_reply_handoff_changed); },
        _ => {},
    }
}

/// `ipc_step_implies_remote_cpu_views_within_domain` for the steps of the IPC page transfer.
proof fn ipc_pages_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcPagesEnter { .. } => { reveal(ipc_pages_enter_step); },
        StepLabel::IpcPagesLockTables { .. } => { reveal(ipc_pages_lock_tables_step); },
        StepLabel::IpcPagesCheck { .. } => { reveal(ipc_pages_check_step); },
        StepLabel::IpcPagesDowngrade => { reveal(ipc_pages_downgrade_step); },
        StepLabel::IpcPagesUnlockTables => { reveal(ipc_pages_unlock_tables_step); },
        StepLabel::IpcPagesFinish { .. } => { reveal(ipc_pages_exit_step); },
        _ => {},
    }
}

/// `ipc_step_implies_remote_cpu_views_within_domain` for the other steps of the `ipc` family.
proof fn ipc_other_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is IpcEndpointTransit || l is IpcEndpointFinish || l is IpcReplyDanglingCallerLocked || l is IpcReplyDanglingCallerFreed || l is IpcReplyWake || l is SetPager,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    reveal(kernel_u_cpu_ownership_wf);
    match l {
        StepLabel::IpcEndpointTransit { .. } => { reveal(ipc_endpoint_transit_step); },
        StepLabel::IpcEndpointFinish => { reveal(ipc_endpoint_exit_step); },
        StepLabel::IpcReplyDanglingCallerLocked => { ipc_reply_dead_caller_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); },
        StepLabel::IpcReplyDanglingCallerFreed => { ipc_reply_dead_caller_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); },
        StepLabel::IpcReplyWake { .. } => { reveal(ipc_reply_wake_step); },
        StepLabel::SetPager { .. } => { reveal(set_pager_step); },
        _ => {},
    }
}

/// A step of the `ipc` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn ipc_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires ipc_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is IpcBlock || l is IpcRendezvous || l is IpcCallHandoff || l is IpcAcceptCall || l is IpcReplyHandoff {
        ipc_handoff_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is IpcPagesEnter || l is IpcPagesLockTables || l is IpcPagesCheck || l is IpcPagesDowngrade || l is IpcPagesUnlockTables || l is IpcPagesFinish {
        ipc_pages_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        ipc_other_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// `pager_step_implies_remote_cpu_views_within_domain` for the labels `ShareCaller4kHold`, `ShareCaller4kEnter`,
/// `ShareCaller4kDowngrade`, `ShareCaller4kExit`, `ShareCaller4kRelease`, `UnmapCaller4kEnter`.
proof fn share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::ShareCaller4kHold { .. } => { reveal(share_caller_4k_hold_step); },
        StepLabel::ShareCaller4kEnter { .. } => { reveal(share_caller_4k_enter_step); },
        StepLabel::ShareCaller4kDowngrade => { reveal(share_caller_4k_downgrade_step); },
        StepLabel::ShareCaller4kExit => { reveal(share_caller_4k_exit_step); },
        StepLabel::ShareCaller4kRelease => { reveal(share_caller_4k_release_step); },
        StepLabel::UnmapCaller4kEnter { .. } => { reveal(unmap_caller_4k_enter_step); },
        _ => {},
    }
}

/// `pager_step_implies_remote_cpu_views_within_domain` for the labels `UnmapCaller4kLeaf`, `UnmapCaller4kTlbFlush`,
/// `UnmapCaller4kTlbVaFlush`, `UnmapCaller4kFlushed`, `UnmapCaller4kRefund`, `UnmapCaller4kExit`.
proof fn unmap_caller_4k_leaf_to_exit_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is UnmapCaller4kLeaf || l is UnmapCaller4kTlbFlush || l is UnmapCaller4kTlbVaFlush || l is UnmapCaller4kFlushed || l is UnmapCaller4kRefund || l is UnmapCaller4kExit,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::UnmapCaller4kLeaf => { reveal(unmap_caller_4k_leaf_step); },
        StepLabel::UnmapCaller4kTlbFlush => { reveal(unmap_caller_4k_flush_step_pre); unmap_caller_4k_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::UnmapCaller4kTlbVaFlush => {
            let range = u.thrd_mp[u.cpu_arr[d as int].current_thrd->Some_0].syscall_progress->Some_0->UnmapCaller4k_range;
            reveal(unmap_caller_4k_flush_step_pre); unmap_caller_4k_tlb_va_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, range.start, range.len, false, x);
        },
        StepLabel::UnmapCaller4kFlushed => { reveal(unmap_caller_4k_record_flush_step); },
        StepLabel::UnmapCaller4kRefund => { reveal(kernel_u_container_quota_4k_increased); reveal(unmap_4k_refund_step); },
        StepLabel::UnmapCaller4kExit => { reveal(unmap_caller_4k_exit_step); },
        _ => {},
    }
}

/// A step of the pager family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own that is
/// neither inside a kernel step nor off.
pub proof fn pager_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires pager_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is ShareCaller4kHold || l is ShareCaller4kEnter || l is ShareCaller4kDowngrade || l is ShareCaller4kExit || l is ShareCaller4kRelease || l is UnmapCaller4kEnter {
        share_caller_4k_hold_to_unmap_caller_4k_enter_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        unmap_caller_4k_leaf_to_exit_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// `kill_container_step_implies_remote_cpu_views_within_domain` for the labels `KillContainerEnter`, `KillContainerMarkChild`,
/// `KillContainerMarkRoot`, `KillContainerRetireRoot`, `KillContainerCpus`, `KillContainerMoveCpu`.
proof fn kill_container_enter_to_move_cpu_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus || l is KillContainerMoveCpu,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillContainerEnter { .. } => { reveal(kill_container_enter_step); },
        StepLabel::KillContainerMarkChild => { reveal(kill_container_mark_child_step); },
        StepLabel::KillContainerMarkRoot => { reveal(kill_container_mark_root_step); },
        StepLabel::KillContainerRetireRoot => { reveal(kill_container_retire_root_step); },
        StepLabel::KillContainerCpus => { reveal(kill_container_mark_cpu_set_step); },
        StepLabel::KillContainerMoveCpu => { kill_container_move_cpu_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        _ => {},
    }
}

/// `kill_container_step_implies_remote_cpu_views_within_domain` for the labels `KillContainerPages`, `KillContainerMovePage`,
/// `KillContainerRetireStage`, `KillContainerRetire`, `KillContainerFinish`.
proof fn kill_container_pages_to_finish_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillContainerPages || l is KillContainerMovePage || l is KillContainerRetireStage || l is KillContainerRetire || l is KillContainerFinish,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillContainerPages => { reveal(kill_container_start_pages_step); },
        StepLabel::KillContainerMovePage { .. } => { reveal(kill_container_move_page_step); },
        StepLabel::KillContainerRetireStage => { reveal(kill_container_start_retire_step); },
        StepLabel::KillContainerRetire => { reveal(kill_container_retire_step); },
        StepLabel::KillContainerFinish => { reveal(kill_container_exit_step); },
        _ => {},
    }
}

/// A step of the `kill_container` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn kill_container_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires kill_container_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is KillContainerEnter || l is KillContainerMarkChild || l is KillContainerMarkRoot || l is KillContainerRetireRoot || l is KillContainerCpus || l is KillContainerMoveCpu {
        kill_container_enter_to_move_cpu_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        kill_container_pages_to_finish_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// `kill_process_step_implies_remote_cpu_views_within_domain` for the labels `KillProcessEnter`, `KillProcessMarkChild`,
/// `KillProcessDanglingCallerWoken`, `KillProcessDanglingCallerFreed`, `KillProcessLockDeadCaller`, `KillProcessDangling`.
proof fn kill_process_enter_to_dangling_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller || l is KillProcessDangling,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillProcessEnter { .. } => { reveal(kill_process_enter_step); },
        StepLabel::KillProcessMarkChild => { reveal(kill_process_mark_child_step); },
        StepLabel::KillProcessDanglingCallerWoken => { reveal(kill_process_dangling_caller_woken_step); },
        StepLabel::KillProcessDanglingCallerFreed => { reveal(kill_process_dangling_caller_freed_step); },
        StepLabel::KillProcessLockDeadCaller => { reveal(kill_process_lock_dead_caller_step); },
        StepLabel::KillProcessDangling => { reveal(kill_process_make_dangling_step); },
        _ => {},
    }
}

/// `kill_process_step_implies_remote_cpu_views_within_domain` for the labels `KillProcessMarkThread`,
/// `KillProcessDequeueScheduled`, `KillProcessDequeueEndpoint`, `KillProcessCpuToIdle`, `KillProcessUnlink`,
/// `KillProcessDescriptorDropped`.
proof fn kill_process_mark_thread_to_descriptor_dropped_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint || l is KillProcessCpuToIdle || l is KillProcessUnlink || l is KillProcessDescriptorDropped,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillProcessMarkThread => { reveal(kill_process_mark_thread_step); },
        StepLabel::KillProcessDequeueScheduled => { reveal(kill_process_kill_scheduled_victim_step); },
        StepLabel::KillProcessDequeueEndpoint => { reveal(kill_process_kill_waiting_victim_step); },
        StepLabel::KillProcessCpuToIdle => { kill_process_cpu_to_idle_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::KillProcessUnlink => { reveal(kill_process_unlink_step); },
        StepLabel::KillProcessDescriptorDropped => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        _ => {},
    }
}

/// `kill_process_step_implies_remote_cpu_views_within_domain` for the labels `KillProcessDeadCallerLocked`,
/// `KillProcessDeadCallerFreed`, `KillProcessWaitingDescriptorDropped`, `KillProcessWaitingEndpointReleased`,
/// `KillProcessWaitingEndpointReleasedToKiller`, `KillProcessCallerWoken`.
proof fn kill_process_dead_caller_locked_to_caller_woken_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillProcessDeadCallerLocked => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessDeadCallerFreed => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessWaitingDescriptorDropped => { kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d); },
        StepLabel::KillProcessWaitingEndpointReleased => { kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d); },
        StepLabel::KillProcessWaitingEndpointReleasedToKiller => { kill_process_waiting_descriptor_step_implies_frame(l, u, u2, d); },
        StepLabel::KillProcessCallerWoken => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        _ => {},
    }
}

/// `kill_process_step_implies_remote_cpu_views_within_domain` for the labels `KillProcessDanglingReclaimed`,
/// `KillProcessEndpointReleased`, `KillProcessDanglingReclaimedToKiller`, `KillProcessEndpointReleasedToKiller`,
/// `KillProcessLockTable`, `KillProcessTableHidden`.
proof fn kill_process_dangling_reclaimed_to_table_hidden_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillProcessDanglingReclaimed || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller || l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillProcessDanglingReclaimed => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessEndpointReleased => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessDanglingReclaimedToKiller => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessEndpointReleasedToKiller => { killed_thread_reclaim_implies_cpus_kept(u, u2, d, u.prc_mp[kill_process_target(u, d)].owning_ctn); },
        StepLabel::KillProcessLockTable => { reveal(kill_process_lock_table_step); },
        StepLabel::KillProcessTableHidden => { reveal(kill_process_hide_table_step); reveal(process_pagetable_lowest_l4_hidden); },
        _ => {},
    }
}

/// `kill_process_step_implies_remote_cpu_views_within_domain` for the labels `KillProcessTlbCleared`, `KillProcessFlushed`,
/// `KillProcessUnownFunctions`, `KillProcessIommuLeaf`, `KillProcessRefund`, `KillProcessQuota`.
proof fn kill_process_tlb_cleared_to_quota_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillProcessTlbCleared => { kill_process_tlb_cleared_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::KillProcessFlushed => { reveal(kill_process_record_flush_step); },
        StepLabel::KillProcessUnownFunctions => { reveal(kernel_u_process_pci_functions_released); reveal(kill_process_unown_functions_step); },
        StepLabel::KillProcessIommuLeaf => { reveal(kernel_u_process_iommu_leaf_removed); reveal(kill_process_iommu_leaf_step); },
        StepLabel::KillProcessRefund => {
            reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(kernel_u_process_quota_increased); reveal(kill_process_refund_step);
        },
        StepLabel::KillProcessQuota => { reveal(kill_process_return_quota_step); },
        _ => {},
    }
}

/// `kill_process_step_implies_remote_cpu_views_within_domain` for the labels `KillProcessUnlockTable`, `KillProcessZombify`,
/// `KillProcessZombieVictim`, `KillProcessZombieRetire`, `KillProcessRetire`, `KillProcessFinish`.
proof fn kill_process_unlock_table_to_finish_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is KillProcessUnlockTable || l is KillProcessZombify || l is KillProcessZombieVictim || l is KillProcessZombieRetire || l is KillProcessRetire || l is KillProcessFinish,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::KillProcessUnlockTable => { reveal(kill_process_unlock_table_step); },
        StepLabel::KillProcessZombify => { reveal(kill_process_zombify_step); },
        StepLabel::KillProcessZombieVictim => { reveal(kill_process_kill_zombie_victim_step); },
        StepLabel::KillProcessZombieRetire => { reveal(kill_process_start_retire_zombie_step); },
        StepLabel::KillProcessRetire => { reveal(kill_process_retire_step); },
        StepLabel::KillProcessFinish => { reveal(kill_process_exit_step); },
        _ => {},
    }
}

/// A step of the `kill_process` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn kill_process_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires kill_process_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is KillProcessEnter || l is KillProcessMarkChild || l is KillProcessDanglingCallerWoken || l is KillProcessDanglingCallerFreed || l is KillProcessLockDeadCaller || l is KillProcessDangling {
        kill_process_enter_to_dangling_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is KillProcessMarkThread || l is KillProcessDequeueScheduled || l is KillProcessDequeueEndpoint || l is KillProcessCpuToIdle || l is KillProcessUnlink || l is KillProcessDescriptorDropped {
        kill_process_mark_thread_to_descriptor_dropped_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is KillProcessDeadCallerLocked || l is KillProcessDeadCallerFreed || l is KillProcessWaitingDescriptorDropped || l is KillProcessWaitingEndpointReleased || l is KillProcessWaitingEndpointReleasedToKiller || l is KillProcessCallerWoken {
        kill_process_dead_caller_locked_to_caller_woken_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is KillProcessDanglingReclaimed || l is KillProcessEndpointReleased || l is KillProcessDanglingReclaimedToKiller || l is KillProcessEndpointReleasedToKiller || l is KillProcessLockTable || l is KillProcessTableHidden {
        kill_process_dangling_reclaimed_to_table_hidden_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is KillProcessTlbCleared || l is KillProcessFlushed || l is KillProcessUnownFunctions || l is KillProcessIommuLeaf || l is KillProcessRefund || l is KillProcessQuota {
        kill_process_tlb_cleared_to_quota_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        kill_process_unlock_table_to_finish_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// `thread_exit_step_implies_remote_cpu_views_within_domain` for the labels `ThreadExitDanglingCallerLocked`,
/// `ThreadExitEnterHeld`, `ThreadExitEnter`, `ThreadExitDrop`, `ThreadExitRelease`, `ThreadExitLockTable`.
proof fn thread_exit_dangling_caller_locked_to_lock_table_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is ThreadExitDanglingCallerLocked || l is ThreadExitEnterHeld || l is ThreadExitEnter || l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::ThreadExitDanglingCallerLocked => { reveal(thread_exit_dangling_caller_locked_step); },
        StepLabel::ThreadExitEnterHeld => { reveal(thread_exit_enter_step); },
        StepLabel::ThreadExitEnter => { reveal(thread_exit_enter_step); },
        StepLabel::ThreadExitDrop => { reveal(thread_exit_drop_step); },
        StepLabel::ThreadExitRelease => { reveal(kernel_u_endpoint_released); reveal(thread_exit_release_step); },
        StepLabel::ThreadExitLockTable => { reveal(thread_exit_lock_table_step); },
        _ => {},
    }
}

/// `thread_exit_step_implies_remote_cpu_views_within_domain` for the labels `ThreadExitTableHidden`, `ThreadExitTlbFlush`,
/// `ThreadExitFlushed`, `ThreadExitUnown`, `ThreadExitIommuLeaf`.
proof fn thread_exit_table_hidden_to_iommu_leaf_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::ThreadExitTableHidden => { reveal(process_pagetable_lowest_l4_hidden); },
        StepLabel::ThreadExitTlbFlush => { reveal(thread_exit_flush_step_pre); reveal(thread_exit_reclaim_step_pre); thread_exit_tlb_flush_step_implies_remote_cpu_views_within_domain(u, u2, d, x); },
        StepLabel::ThreadExitFlushed => { reveal(thread_exit_record_flush_step); },
        StepLabel::ThreadExitUnown => { reveal(kernel_u_process_pci_functions_released); reveal(thread_exit_unown_functions_step); },
        StepLabel::ThreadExitIommuLeaf => { reveal(kernel_u_process_iommu_leaf_removed); reveal(thread_exit_iommu_leaf_step); },
        _ => {},
    }
}

/// `thread_exit_step_implies_remote_cpu_views_within_domain` for the labels `ThreadExitRefund`, `ThreadExitQuota`,
/// `ThreadExitUnlockTable`, `ThreadExitFinish`, `ThreadExitZombie`.
proof fn thread_exit_refund_to_zombie_steps_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires l is ThreadExitRefund || l is ThreadExitQuota || l is ThreadExitUnlockTable || l is ThreadExitFinish || l is ThreadExitZombie,
        labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    match l {
        StepLabel::ThreadExitRefund => {
            reveal(kernel_u_container_quota_1g_increased); reveal(kernel_u_container_quota_2m_increased); reveal(kernel_u_container_quota_4k_increased); reveal(thread_exit_refund_step);
        },
        StepLabel::ThreadExitQuota => { reveal(thread_exit_return_quota_step); },
        StepLabel::ThreadExitUnlockTable => { reveal(thread_exit_unlock_table_step); },
        StepLabel::ThreadExitFinish => { reveal(kernel_u_thread_exit_changed); reveal(thread_exit_exit_step); },
        StepLabel::ThreadExitZombie => { reveal(thread_exit_zombify_step); },
        _ => {},
    }
}

/// A step of the `thread_exit` family of a cpu of the domain rooted at `x` changes the view of no cpu outside `x` other than its own
/// that is neither inside a kernel step nor off.
pub proof fn thread_exit_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires thread_exit_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if l is ThreadExitDanglingCallerLocked || l is ThreadExitEnterHeld || l is ThreadExitEnter || l is ThreadExitDrop || l is ThreadExitRelease || l is ThreadExitLockTable {
        thread_exit_dangling_caller_locked_to_lock_table_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else if l is ThreadExitTableHidden || l is ThreadExitTlbFlush || l is ThreadExitFlushed || l is ThreadExitUnown || l is ThreadExitIommuLeaf {
        thread_exit_table_hidden_to_iommu_leaf_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    } else {
        thread_exit_refund_to_zombie_steps_implies_remote_cpu_views_within_domain(l, u, u2, d, x);
    }
}

/// A kernel step that is no hardware step, of a cpu of the domain rooted at `x`, changes the view of no cpu outside `x` other
/// than its own that is neither inside a kernel step nor off.
pub proof fn kernel_step_implies_remote_cpu_views_within_domain(l: StepLabel, u: KernelU, u2: KernelU, d: CpuId, x: RwLockContainerPtr)
    requires
        !hardware_label(l), labeled_step(l, u, u2, d), kernel_u_ownership_wf(u), steps_in_domain(u, d, x), u.ctn_mp.dom().contains(x),
    ensures remote_cpu_views_within_domain(u, u2, d, x),
{
    if map_4k_label(l) { map_4k_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if map_2m_label(l) { map_2m_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if map_1g_label(l) { map_1g_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if iommu_label(l) { iommu_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if quota_cpu_label(l) { quota_cpu_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if pci_bar_label(l) { pci_bar_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if create_label(l) { create_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if ipc_label(l) { ipc_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if pager_label(l) { pager_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if kill_container_label(l) { kill_container_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else if kill_process_label(l) { kill_process_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
    else { thread_exit_step_implies_remote_cpu_views_within_domain(l, u, u2, d, x); }
}

/// A step that changes the view of no cpu outside `x` other than `d` that is neither inside a kernel step nor off drains no
/// buffer holding stores of a cpu outside `x` other than `d`: a cpu with stores is neither (`store_buffers_covered`).
pub proof fn remote_cpu_views_within_domain_implies_drains_within_domain(old: MemState, new_u: KernelU, l: StepLabel, d: CpuId, x: RwLockContainerPtr)
    requires store_buffers_covered(old), remote_cpu_views_within_domain(old.u, new_u, d, x),
    ensures drains_within_domain(old, new_u, l, d, x),
{
    assert forall|c: CpuId| #![trigger old.bufs[c as int]] index_valid(NUM_CPUS, c) && c != d && drained(l, old.u, new_u, d, c) && old.bufs[c as int].len() > 0
        implies in_domain(old.u, x, old.u.cpu_arr[c as int].owning_ctn) by {
        assert(store_covered(old.u, c, old.bufs[c as int][0]));
        assert(old.u.cpu_arr[c as int] == old.u.cpu_arr[c as int]);
    };
}
} // verus!
