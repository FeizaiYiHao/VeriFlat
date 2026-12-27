//! Two-run noninterference: syscall results. Between the same two steps of `b` in two runs, a cpu of `b` reads the same result of
//! every syscall whose output-consistency (`*_oc`) lemma exists, given that lemma's own conditions on the first state.

use vstd::prelude::*;
use crate::*;
use crate::{ni_alloc_quota::*, ni_return_quota::*, ni_cpu_hotplug::*, ni_iommu_map_4k::*, ni_iommu_unmap_4k::*, ni_ipc::*, ni_kill_container::*, ni_kill_process::*, ni_kill_empty::*,
    ni_mmap_1g::*, ni_mmap_2m::*, ni_mmap_4k::*, ni_new_container::*, ni_new_endpoint::*, ni_new_process::*, ni_new_thread::*, ni_pci::*, ni_pci_bar::*,
    ni_rebalance::*, ni_schedule::*, ni_thread_exit::*, ni_unmap_1g::*, ni_unmap_2m::*, ni_unmap_4k::*};
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*, syscall_return_quota_spec::*,
    syscall_return_quota_1g_spec::*};
use veriflat_syscall_cpu_hotplug::syscall_cpu_hotplug::{syscall_cpu_offline_check_spec::*, syscall_cpu_hotplug_spec::*};
use veriflat_syscall_iommu_map_4k::syscall_iommu_map_4k::syscall_iommu_map_4k_spec::*;
use veriflat_syscall_iommu_unmap_4k::syscall_iommu_unmap_4k::syscall_iommu_unmap_4k_spec::*;
use veriflat_syscall_ipc::syscall_ipc::{syscall_ipc_call_spec::*, syscall_ipc_caller_pcid_spec::*, syscall_ipc_spec::*};
use veriflat_syscall_kill_process::{syscall_kill_container::syscall_kill_container_spec::*, syscall_kill_process::syscall_kill_process_spec::*};
use veriflat_syscall_mmap_1g::syscall_mmap_1g::syscall_mmap_1g_spec::*;
use veriflat_syscall_mmap_2m::syscall_mmap_2m::syscall_mmap_2m_spec::*;
use veriflat_syscall_mmap_4k::syscall_mmap_4k::syscall_mmap_4k_spec::*;
use veriflat_syscall_new_container::syscall_new_container::syscall_new_container_spec::*;
use veriflat_syscall_new_process::syscall_new_process::syscall_new_process_spec::*;
use veriflat_syscall_new_process::syscall_new_process_share_pcid::syscall_new_process_share_pcid_spec::*;
use veriflat_syscall_new_thread::{syscall_new_endpoint::syscall_new_endpoint_spec::*, syscall_new_thread::syscall_new_thread_spec::*};
use veriflat_syscall_pci::syscall_pci::syscall_pci_spec::*;
use veriflat_syscall_pci_bar::syscall_pci_bar::syscall_pci_bar_spec::*;
use veriflat_syscall_schedule::{rebalance_pull::rebalance_pull_spec::*, syscall_schedule::syscall_schedule_spec::*};
use veriflat_syscall_thread_exit::syscall_thread_exit::syscall_thread_exit_spec::*;
use veriflat_syscall_unmap_1g::syscall_unmap_1g::syscall_unmap_1g_spec::*;
use veriflat_syscall_unmap_2m::syscall_unmap_2m::syscall_unmap_2m_spec::*;
use veriflat_syscall_unmap_4k::syscall_unmap_4k::syscall_unmap_4k_spec::*;

verus! {
/// Under the hypotheses of `two_runs_with_equal_domain_steps_implies_equal_domain_views`, with well-formed first states (which the
/// traces give whenever they take a step), at a state `i` of the first run and `j` of the second between the same two steps of `b`
/// (segment `k`), a cpu `cpu_id` of `b` reads the same result of every syscall in both runs. A call that write-locks its container in
/// its first step decides its later checks in the state its second section starts from: for those calls the results agree between
/// the pairs (`i`, `i2`) and (`j`, `j2`), with `i2` and `j2` between the same two steps of `b` (segment `k2`) and, when the cpu runs
/// at `i`, the cpu still running the same thread of the same process and container there. Each conjunct carries the conditions of its `*_oc` lemma on the first
/// state: a running cpu, the step's precondition, and the IPC peer-side objects outside `b` that the result reads.
pub proof fn two_runs_with_equal_domain_steps_implies_equal_results(
    us1: Seq<KernelU>, labels1: Seq<StepLabel>, cpus1: Seq<CpuId>, steppers1: Seq<RwLockContainerPtr>, domains1: Set<RwLockContainerPtr>, bsteps1: Seq<int>, c1: RwLockContainerPtr,
    us2: Seq<KernelU>, labels2: Seq<StepLabel>, cpus2: Seq<CpuId>, steppers2: Seq<RwLockContainerPtr>, domains2: Set<RwLockContainerPtr>, bsteps2: Seq<int>, c2: RwLockContainerPtr,
    b: RwLockContainerPtr, k: int, i: int, j: int, k2: int, i2: int, j2: int, cpu_id: CpuId)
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
        kernel_u_ownership_wf(us1[0]), kernel_u_ownership_wf(us2[0]),
        0 <= k <= bsteps1.len(),
        segment_lo(bsteps1, k) <= i <= segment_hi(bsteps1, labels1.len() as int, k),
        segment_lo(bsteps2, k) <= j <= segment_hi(bsteps2, labels2.len() as int, k),
        0 <= k2 <= bsteps1.len(),
        segment_lo(bsteps1, k2) <= i2 <= segment_hi(bsteps1, labels1.len() as int, k2),
        segment_lo(bsteps2, k2) <= j2 <= segment_hi(bsteps2, labels2.len() as int, k2),
        steps_in_domain(us1[i], cpu_id, b),
    ensures
        (us1[i].cpu_arr[cpu_id as int].state is Running ==> us1[i2].cpu_arr[cpu_id as int].state is Running && steps_in_domain(us1[i2], cpu_id, b)
            && us1[i2].cpu_arr[cpu_id as int].owning_ctn == us1[i].cpu_arr[cpu_id as int].owning_ctn
            && us1[i2].cpu_arr[cpu_id as int].current_prc == us1[i].cpu_arr[cpu_id as int].current_prc
            && us1[i2].cpu_arr[cpu_id as int].current_thrd == us1[i].cpu_arr[cpu_id as int].current_thrd) ==> {
            &&& forall|n: usize| #![trigger alloc_quota_4k_syscall_result(us1[i], us1[i2], cpu_id, n)]
                alloc_quota_4k_syscall_result(us1[i], us1[i2], cpu_id, n) == alloc_quota_4k_syscall_result(us2[j], us2[j2], cpu_id, n)
            &&& forall|n: usize| #![trigger alloc_quota_2m_syscall_result(us1[i], us1[i2], cpu_id, n)]
                alloc_quota_2m_syscall_result(us1[i], us1[i2], cpu_id, n) == alloc_quota_2m_syscall_result(us2[j], us2[j2], cpu_id, n)
            &&& forall|n: usize| #![trigger alloc_quota_1g_syscall_result(us1[i], us1[i2], cpu_id, n)]
                alloc_quota_1g_syscall_result(us1[i], us1[i2], cpu_id, n) == alloc_quota_1g_syscall_result(us2[j], us2[j2], cpu_id, n)
            &&& forall|n: usize| #![trigger return_quota_4k_syscall_result(us1[i], us1[i2], cpu_id, n)]
                return_quota_4k_syscall_result(us1[i], us1[i2], cpu_id, n) == return_quota_4k_syscall_result(us2[j], us2[j2], cpu_id, n)
            &&& forall|n: usize| #![trigger return_quota_2m_syscall_result(us1[i], us1[i2], cpu_id, n)]
                return_quota_2m_syscall_result(us1[i], us1[i2], cpu_id, n) == return_quota_2m_syscall_result(us2[j], us2[j2], cpu_id, n)
            &&& forall|n: usize| #![trigger return_quota_1g_syscall_result(us1[i], us1[i2], cpu_id, n)]
                return_quota_1g_syscall_result(us1[i], us1[i2], cpu_id, n) == return_quota_1g_syscall_result(us2[j], us2[j2], cpu_id, n)
            &&& forall|e: EndpointIdx| #![trigger new_endpoint_syscall_result(us1[i], us1[i2], cpu_id, e)]
                new_endpoint_syscall_result(us1[i], us1[i2], cpu_id, e) == new_endpoint_syscall_result(us2[j], us2[j2], cpu_id, e)
            &&& forall|c: usize, n: CpuId| #![trigger cpu_offline_request_child_syscall_result(us1[i], us1[i2], cpu_id, c, n)]
                cpu_offline_request_child_syscall_result(us1[i], us1[i2], cpu_id, c, n) == cpu_offline_request_child_syscall_result(us2[j], us2[j2], cpu_id, c, n)
            &&& forall|c: usize, n: CpuId| #![trigger cpu_online_child_syscall_result(us1[i], us1[i2], cpu_id, c, n)]
                cpu_online_child_syscall_result(us1[i], us1[i2], cpu_id, c, n) == cpu_online_child_syscall_result(us2[j], us2[j2], cpu_id, c, n)
            &&& forall|iova: VAddr, r: usize| #![trigger iommu_unmap_4k_syscall_result(us1[i], us1[i2], cpu_id, iova, r)]
                iommu_unmap_4k_syscall_result(us1[i], us1[i2], cpu_id, iova, r) == iommu_unmap_4k_syscall_result(us2[j], us2[j2], cpu_id, iova, r)
            &&& forall|c: usize| #![trigger kill_container_syscall_result(us1[i], us1[i2], cpu_id, c)]
                kill_container_syscall_result(us1[i], us1[i2], cpu_id, c) == kill_container_syscall_result(us2[j], us2[j2], cpu_id, c)
            &&& forall|va: VAddr, r: usize, funding: usize, quota: usize, transfer: CpuId, e: Option<EndpointIdx>|
                #![trigger new_container_syscall_result(us1[i], us1[i2], cpu_id, va, r, funding, quota, transfer, e)]
                new_container_syscall_result(us1[i], us1[i2], cpu_id, va, r, funding, quota, transfer, e)
                    == new_container_syscall_result(us2[j], us2[j2], cpu_id, va, r, funding, quota, transfer, e)
        },
        us1[i].cpu_arr[cpu_id as int].state is Running ==> {
            &&& forall|n: usize| #![trigger alloc_thread_quota_4k_syscall_result(us1[i], cpu_id, n)]
                alloc_thread_quota_4k_syscall_result(us1[i], cpu_id, n) == alloc_thread_quota_4k_syscall_result(us2[j], cpu_id, n)
            &&& forall|n: usize| #![trigger alloc_thread_quota_2m_syscall_result(us1[i], cpu_id, n)]
                alloc_thread_quota_2m_syscall_result(us1[i], cpu_id, n) == alloc_thread_quota_2m_syscall_result(us2[j], cpu_id, n)
            &&& forall|n: usize| #![trigger alloc_thread_quota_1g_syscall_result(us1[i], cpu_id, n)]
                alloc_thread_quota_1g_syscall_result(us1[i], cpu_id, n) == alloc_thread_quota_1g_syscall_result(us2[j], cpu_id, n)
            &&& forall|n: usize| #![trigger return_thread_quota_4k_syscall_result(us1[i], cpu_id, n)]
                return_thread_quota_4k_syscall_result(us1[i], cpu_id, n) == return_thread_quota_4k_syscall_result(us2[j], cpu_id, n)
            &&& forall|n: usize| #![trigger return_thread_quota_2m_syscall_result(us1[i], cpu_id, n)]
                return_thread_quota_2m_syscall_result(us1[i], cpu_id, n) == return_thread_quota_2m_syscall_result(us2[j], cpu_id, n)
            &&& forall|n: usize| #![trigger return_thread_quota_1g_syscall_result(us1[i], cpu_id, n)]
                return_thread_quota_1g_syscall_result(us1[i], cpu_id, n) == return_thread_quota_1g_syscall_result(us2[j], cpu_id, n)
            &&& forall|va: VAddr, iova: VAddr, r: usize| #![trigger iommu_map_4k_syscall_result(us1[i], cpu_id, va, iova, r)]
                iommu_map_4k_syscall_result(us1[i], cpu_id, va, iova, r) == iommu_map_4k_syscall_result(us2[j], cpu_id, va, iova, r)
            &&& forall|va: VAddr, r: usize| #![trigger mmap_4k_syscall_result(us1[i], cpu_id, va, r)] mmap_4k_syscall_result(us1[i], cpu_id, va, r) == mmap_4k_syscall_result(us2[j], cpu_id, va, r)
            &&& forall|va: VAddr, r: usize| #![trigger mmap_2m_syscall_result(us1[i], cpu_id, va, r)] mmap_2m_syscall_result(us1[i], cpu_id, va, r) == mmap_2m_syscall_result(us2[j], cpu_id, va, r)
            &&& forall|va: VAddr, r: usize| #![trigger mmap_1g_syscall_result(us1[i], cpu_id, va, r)] mmap_1g_syscall_result(us1[i], cpu_id, va, r) == mmap_1g_syscall_result(us2[j], cpu_id, va, r)
            &&& forall|va: VAddr, r: usize| #![trigger unmap_4k_syscall_result(us1[i], cpu_id, va, r)] unmap_4k_syscall_result(us1[i], cpu_id, va, r) == unmap_4k_syscall_result(us2[j], cpu_id, va, r)
            &&& forall|va: VAddr, r: usize| #![trigger unmap_2m_syscall_result(us1[i], cpu_id, va, r)] unmap_2m_syscall_result(us1[i], cpu_id, va, r) == unmap_2m_syscall_result(us2[j], cpu_id, va, r)
            &&& forall|va: VAddr, r: usize| #![trigger unmap_1g_syscall_result(us1[i], cpu_id, va, r)] unmap_1g_syscall_result(us1[i], cpu_id, va, r) == unmap_1g_syscall_result(us2[j], cpu_id, va, r)
            &&& forall|va: VAddr, r: usize, e: Option<EndpointIdx>, iommu: bool| #![trigger new_process_syscall_result(us1[i], cpu_id, va, r, e, iommu)]
                new_process_syscall_result(us1[i], cpu_id, va, r, e, iommu) == new_process_syscall_result(us2[j], cpu_id, va, r, e, iommu)
            &&& forall|va: VAddr, r: usize| #![trigger new_process_share_pcid_syscall_result(us1[i], cpu_id, va, r)]
                new_process_share_pcid_syscall_result(us1[i], cpu_id, va, r) == new_process_share_pcid_syscall_result(us2[j], cpu_id, va, r)
            &&& forall|e: Option<EndpointIdx>| #![trigger new_thread_syscall_result(us1[i], cpu_id, e)] new_thread_syscall_result(us1[i], cpu_id, e) == new_thread_syscall_result(us2[j], cpu_id, e)
            &&& forall|bus: usize, dev: usize, fun: usize| #![trigger pci_attach_dma_syscall_result(us1[i], cpu_id, bus, dev, fun)]
                pci_attach_dma_syscall_result(us1[i], cpu_id, bus, dev, fun) == pci_attach_dma_syscall_result(us2[j], cpu_id, bus, dev, fun)
            &&& forall|bus: usize, dev: usize, fun: usize| #![trigger pci_claim_syscall_result(us1[i], cpu_id, bus, dev, fun)]
                pci_claim_syscall_result(us1[i], cpu_id, bus, dev, fun) == pci_claim_syscall_result(us2[j], cpu_id, bus, dev, fun)
            &&& forall|slot: usize, index: usize, va: VAddr| #![trigger map_pci_bar_4k_syscall_result(us1[i], cpu_id, slot, index, va)]
                map_pci_bar_4k_syscall_result(us1[i], cpu_id, slot, index, va) == map_pci_bar_4k_syscall_result(us2[j], cpu_id, slot, index, va)
            &&& forall|slot: usize, index: usize, va: VAddr| #![trigger map_pci_bar_2m_syscall_result(us1[i], cpu_id, slot, index, va)]
                map_pci_bar_2m_syscall_result(us1[i], cpu_id, slot, index, va) == map_pci_bar_2m_syscall_result(us2[j], cpu_id, slot, index, va)
            &&& forall|va: VAddr| #![trigger unmap_pci_bar_4k_syscall_result(us1[i], cpu_id, va)] unmap_pci_bar_4k_syscall_result(us1[i], cpu_id, va) == unmap_pci_bar_4k_syscall_result(us2[j], cpu_id, va)
            &&& forall|va: VAddr| #![trigger unmap_pci_bar_2m_syscall_result(us1[i], cpu_id, va)] unmap_pci_bar_2m_syscall_result(us1[i], cpu_id, va) == unmap_pci_bar_2m_syscall_result(us2[j], cpu_id, va)
            &&& caller_pcid_syscall_result(us1[i], cpu_id) == caller_pcid_syscall_result(us2[j], cpu_id)
            &&& forall|e: EndpointIdx, w: ThreadState, blocking: bool| #![trigger ipc_entry_result(us1[i], cpu_id, e, w, blocking)]
                edp_idx_valid(e) && ({
                    let peer = us1[i].edp_mp[us1[i].thrd_mp[us1[i].cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
                    us1[i].thrd_mp[peer].being_killed == us2[j].thrd_mp[peer].being_killed
                }) ==> ipc_entry_result(us1[i], cpu_id, e, w, blocking) == ipc_entry_result(us2[j], cpu_id, e, w, blocking)
            &&& forall|e: EndpointIdx| #![trigger ipc_reply_and_receive_entry_result(us1[i], cpu_id, e)]
                edp_idx_valid(e) && ({
                    let caller = us1[i].thrd_mp[us1[i].cpu_arr[cpu_id as int].current_thrd->Some_0].caller->Some_0;
                    us1[i].thrd_mp[caller].being_killed == us2[j].thrd_mp[caller].being_killed
                }) ==> ipc_reply_and_receive_entry_result(us1[i], cpu_id, e) == ipc_reply_and_receive_entry_result(us2[j], cpu_id, e)
        },
        forall|n: CpuId| #![trigger cpu_offline_request_syscall_result(us1[i], cpu_id, n)]
            cpu_offline_request_syscall_result(us1[i], cpu_id, n) == cpu_offline_request_syscall_result(us2[j], cpu_id, n),
        forall|n: CpuId| #![trigger cpu_online_syscall_result(us1[i], cpu_id, n)] cpu_online_syscall_result(us1[i], cpu_id, n) == cpu_online_syscall_result(us2[j], cpu_id, n),
        forall|c: usize| #![trigger kill_process_syscall_result(us1[i], cpu_id, c)] kill_process_syscall_result(us1[i], cpu_id, c) == kill_process_syscall_result(us2[j], cpu_id, c),
        thread_exit_syscall_result(us1[i], cpu_id) == thread_exit_syscall_result(us2[j], cpu_id),
        rebalance_pull_syscall_result(us1[i], cpu_id) == rebalance_pull_syscall_result(us2[j], cpu_id),
        schedule_syscall_result(us1[i], cpu_id) == schedule_syscall_result(us2[j], cpu_id),
        cpu_offline_check_syscall_result(us1[i], cpu_id) == cpu_offline_check_syscall_result(us2[j], cpu_id),
        forall|e: EndpointIdx| #![trigger ipc_accept_call_result(us1[i], cpu_id, e)]
            ipc_accept_call_step_pre(us1[i], cpu_id, e) && ({
                let peer = us1[i].edp_mp[us1[i].thrd_mp[us1[i].cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
                us1[i].thrd_mp[peer].ipc_payload == us2[j].thrd_mp[peer].ipc_payload
            }) ==> ipc_accept_call_result(us1[i], cpu_id, e) == ipc_accept_call_result(us2[j], cpu_id, e),
        forall|e: EndpointIdx, w: ThreadState, payload: IpcPayload| #![trigger ipc_rendezvous_result(us1[i], cpu_id, e, w, payload)]
            ipc_rendezvous_step_pre(us1[i], cpu_id, e, w, payload) && ({
                let peer = us1[i].edp_mp[us1[i].thrd_mp[us1[i].cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
                let sent = if w is SENDING { payload } else { us1[i].thrd_mp[peer].ipc_payload };
                &&& us1[i].thrd_mp[peer] == us2[j].thrd_mp[peer]
                &&& sent matches IpcPayload::Cpu { cpu_id: transfer } ==> us1[i].cpu_arr[transfer as int] == us2[j].cpu_arr[transfer as int]
                &&& sent is Pci ==> us1[i].prc_mp[us1[i].thrd_mp[peer].owning_prc] == us2[j].prc_mp[us1[i].thrd_mp[peer].owning_prc]
            }) ==> ipc_rendezvous_result(us1[i], cpu_id, e, w, payload) == ipc_rendezvous_result(us2[j], cpu_id, e, w, payload),
        ipc_endpoint_exit_step_pre(us1[i], cpu_id) && ({
            let progress = us1[i].thrd_mp[us1[i].cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0;
            let peer = us1[i].thrd_mp[progress->IpcEndpoint_peer];
            let source_endpoint = peer.edp_descriptors[peer.ipc_payload->Endpoint_edp_idx as int]->Some_0;
            &&& peer == us2[j].thrd_mp[progress->IpcEndpoint_peer]
            &&& progress->IpcEndpoint_caller_sends ==> us1[i].ctn_mp[peer.owning_ctn] == us2[j].ctn_mp[peer.owning_ctn]
            &&& !progress->IpcEndpoint_caller_sends ==> us1[i].edp_mp[source_endpoint] == us2[j].edp_mp[source_endpoint]
        }) ==> ipc_endpoint_finish_result(us1[i], cpu_id) == ipc_endpoint_finish_result(us2[j], cpu_id),
        forall|e: EndpointIdx| #![trigger ipc_pages_check_step_pre(us1[i], cpu_id, e)]
            ipc_pages_check_step_pre(us1[i], cpu_id, e) && ({
                let peer_ptr = us1[i].thrd_mp[us1[i].cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->IpcPages_peer;
                let peer = us1[i].thrd_mp[peer_ptr];
                &&& us2[j].thrd_mp.dom().contains(peer_ptr) && peer == us2[j].thrd_mp[peer_ptr]
                &&& us1[i].prc_mp[peer.owning_prc] == us2[j].prc_mp[peer.owning_prc]
                &&& us1[i].ctn_mp[peer.owning_ctn] == us2[j].ctn_mp[peer.owning_ctn]
            }) ==> ipc_pages_check_result(us1[i], cpu_id) == ipc_pages_check_result(us2[j], cpu_id),
{
    let (u1, u2, m1, m2) = (us1[i], us2[j], us1[i2], us2[j2]);
    two_runs_segment_states_implies_wf_equal_views_and_isolated(us1, labels1, cpus1, steppers1, domains1, bsteps1, c1, us2, labels2, cpus2, steppers2, domains2, bsteps2, c2, b, k, i, j);
    two_runs_segment_states_implies_wf_equal_views_and_isolated(us1, labels1, cpus1, steppers1, domains1, bsteps1, c1, us2, labels2, cpus2, steppers2, domains2, bsteps2, c2, b, k2, i2, j2);
    if u1.cpu_arr[cpu_id as int].state is Running ==> m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
        && m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn && m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
        && m1.cpu_arr[cpu_id as int].current_thrd == u1.cpu_arr[cpu_id as int].current_thrd {
        two_run_container_locking_call_results_equal(u1, m1, u2, m2, cpu_id, b);
    }
    if u1.cpu_arr[cpu_id as int].state is Running {
        two_run_running_cpu_memory_call_results_equal(u1, u2, cpu_id, b); two_run_running_cpu_object_call_results_equal(u1, u2, cpu_id, b, c1);
    }
    two_run_scheduling_call_results_equal(u1, u2, cpu_id, b); two_run_ipc_peer_call_results_equal(u1, u2, cpu_id, b);
}

/// The states `i` of the first run and `j` of the second between the same two steps of `b` (segment `k`) are well formed, give `b`
/// the same view, and isolate `b` from `c1` (the per-segment part of `two_runs_with_equal_domain_steps_implies_equal_results`).
proof fn two_runs_segment_states_implies_wf_equal_views_and_isolated(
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
        kernel_u_ownership_wf(us1[0]), kernel_u_ownership_wf(us2[0]),
        0 <= k <= bsteps1.len(),
        segment_lo(bsteps1, k) <= i <= segment_hi(bsteps1, labels1.len() as int, k),
        segment_lo(bsteps2, k) <= j <= segment_hi(bsteps2, labels2.len() as int, k),
    ensures
        0 <= i <= labels1.len(), 0 <= j <= labels2.len(), kernel_u_ownership_wf(us1[i]), kernel_u_ownership_wf(us2[j]),
        domain_view(us1[i], b) =~~= domain_view(us2[j], b), isolated(us1[i], b, c1), isolated(us1[i], c1, b),
{
    two_runs_with_equal_domain_steps_implies_equal_domain_views(us1, labels1, cpus1, steppers1, domains1, bsteps1, c1, us2, labels2, cpus2, steppers2, domains2, bsteps2, c2, b, k, i, j);
    pairwise_isolated_domains_trace_implies_isolated_and_view_unchanged(us1, labels1, cpus1, steppers1, domains1, b, i, i);
    assert(isolated(us1[i], b, c1) && isolated(us1[i], c1, b));
    assert(0 <= i <= labels1.len() && 0 <= j <= labels2.len()) by {
        if k > 0 { assert(bsteps1[k - 1] >= 0 && bsteps2[k - 1] >= 0); }
        if k < bsteps1.len() { assert(bsteps1[k] < steppers1.len() && bsteps2[k] < steppers2.len()); }
    };
    assert(kernel_u_ownership_wf(us1[i])) by {
        if i < labels1.len() { assert(labeled_step(labels1[i], us1[i], us1[i + 1], cpus1[i])); }
        else if i > 0 { assert(labeled_step(labels1[i - 1], us1[i - 1], us1[i - 1 + 1], cpus1[i - 1]) && i - 1 + 1 == i); }
    };
    assert(kernel_u_ownership_wf(us2[j])) by {
        if j < labels2.len() { assert(labeled_step(labels2[j], us2[j], us2[j + 1], cpus2[j])); }
        else if j > 0 { assert(labeled_step(labels2[j - 1], us2[j - 1], us2[j - 1 + 1], cpus2[j - 1]) && j - 1 + 1 == j); }
    };
}

/// The results of the calls that write-lock their container in their first step, for `two_runs_with_equal_domain_steps_implies_equal_results`.
proof fn two_run_container_locking_call_results_equal(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1), u1.ctn_mp.dom().contains(b), m1.ctn_mp.dom().contains(b),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
            &&& m1.cpu_arr[cpu_id as int].current_thrd == u1.cpu_arr[cpu_id as int].current_thrd
        },
        domain_view(u1, b) =~~= domain_view(u2, b), domain_view(m1, b) =~~= domain_view(m2, b),
    ensures
        forall|n: usize| #![trigger alloc_quota_4k_syscall_result(u1, m1, cpu_id, n)]
            alloc_quota_4k_syscall_result(u1, m1, cpu_id, n) == alloc_quota_4k_syscall_result(u2, m2, cpu_id, n),
        forall|n: usize| #![trigger alloc_quota_2m_syscall_result(u1, m1, cpu_id, n)]
            alloc_quota_2m_syscall_result(u1, m1, cpu_id, n) == alloc_quota_2m_syscall_result(u2, m2, cpu_id, n),
        forall|n: usize| #![trigger alloc_quota_1g_syscall_result(u1, m1, cpu_id, n)]
            alloc_quota_1g_syscall_result(u1, m1, cpu_id, n) == alloc_quota_1g_syscall_result(u2, m2, cpu_id, n),
        forall|n: usize| #![trigger return_quota_4k_syscall_result(u1, m1, cpu_id, n)]
            return_quota_4k_syscall_result(u1, m1, cpu_id, n) == return_quota_4k_syscall_result(u2, m2, cpu_id, n),
        forall|n: usize| #![trigger return_quota_2m_syscall_result(u1, m1, cpu_id, n)]
            return_quota_2m_syscall_result(u1, m1, cpu_id, n) == return_quota_2m_syscall_result(u2, m2, cpu_id, n),
        forall|n: usize| #![trigger return_quota_1g_syscall_result(u1, m1, cpu_id, n)]
            return_quota_1g_syscall_result(u1, m1, cpu_id, n) == return_quota_1g_syscall_result(u2, m2, cpu_id, n),
        forall|e: EndpointIdx| #![trigger new_endpoint_syscall_result(u1, m1, cpu_id, e)]
            new_endpoint_syscall_result(u1, m1, cpu_id, e) == new_endpoint_syscall_result(u2, m2, cpu_id, e),
        forall|c: usize, n: CpuId| #![trigger cpu_offline_request_child_syscall_result(u1, m1, cpu_id, c, n)]
            cpu_offline_request_child_syscall_result(u1, m1, cpu_id, c, n) == cpu_offline_request_child_syscall_result(u2, m2, cpu_id, c, n),
        forall|c: usize, n: CpuId| #![trigger cpu_online_child_syscall_result(u1, m1, cpu_id, c, n)]
            cpu_online_child_syscall_result(u1, m1, cpu_id, c, n) == cpu_online_child_syscall_result(u2, m2, cpu_id, c, n),
        forall|iova: VAddr, r: usize| #![trigger iommu_unmap_4k_syscall_result(u1, m1, cpu_id, iova, r)]
            iommu_unmap_4k_syscall_result(u1, m1, cpu_id, iova, r) == iommu_unmap_4k_syscall_result(u2, m2, cpu_id, iova, r),
        forall|c: usize| #![trigger kill_container_syscall_result(u1, m1, cpu_id, c)]
            kill_container_syscall_result(u1, m1, cpu_id, c) == kill_container_syscall_result(u2, m2, cpu_id, c),
        forall|va: VAddr, r: usize, funding: usize, quota: usize, transfer: CpuId, e: Option<EndpointIdx>|
            #![trigger new_container_syscall_result(u1, m1, cpu_id, va, r, funding, quota, transfer, e)]
            new_container_syscall_result(u1, m1, cpu_id, va, r, funding, quota, transfer, e)
                == new_container_syscall_result(u2, m2, cpu_id, va, r, funding, quota, transfer, e),
{
    assert forall|n: usize| #![trigger alloc_quota_4k_syscall_result(u1, m1, cpu_id, n)]
        alloc_quota_4k_syscall_result(u1, m1, cpu_id, n) == alloc_quota_4k_syscall_result(u2, m2, cpu_id, n) by { alloc_quota_4k_syscall_result_oc(u1, m1, u2, m2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger alloc_quota_2m_syscall_result(u1, m1, cpu_id, n)]
        alloc_quota_2m_syscall_result(u1, m1, cpu_id, n) == alloc_quota_2m_syscall_result(u2, m2, cpu_id, n) by { alloc_quota_2m_syscall_result_oc(u1, m1, u2, m2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger alloc_quota_1g_syscall_result(u1, m1, cpu_id, n)]
        alloc_quota_1g_syscall_result(u1, m1, cpu_id, n) == alloc_quota_1g_syscall_result(u2, m2, cpu_id, n) by { alloc_quota_1g_syscall_result_oc(u1, m1, u2, m2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger return_quota_4k_syscall_result(u1, m1, cpu_id, n)]
        return_quota_4k_syscall_result(u1, m1, cpu_id, n) == return_quota_4k_syscall_result(u2, m2, cpu_id, n) by { return_quota_4k_syscall_result_oc(u1, m1, u2, m2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger return_quota_2m_syscall_result(u1, m1, cpu_id, n)]
        return_quota_2m_syscall_result(u1, m1, cpu_id, n) == return_quota_2m_syscall_result(u2, m2, cpu_id, n) by { return_quota_2m_syscall_result_oc(u1, m1, u2, m2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger return_quota_1g_syscall_result(u1, m1, cpu_id, n)]
        return_quota_1g_syscall_result(u1, m1, cpu_id, n) == return_quota_1g_syscall_result(u2, m2, cpu_id, n) by { return_quota_1g_syscall_result_oc(u1, m1, u2, m2, cpu_id, n, b); };
    assert forall|e: EndpointIdx| #![trigger new_endpoint_syscall_result(u1, m1, cpu_id, e)]
        new_endpoint_syscall_result(u1, m1, cpu_id, e) == new_endpoint_syscall_result(u2, m2, cpu_id, e) by { new_endpoint_syscall_result_oc(u1, m1, u2, m2, cpu_id, e, b); };
    assert forall|c: usize, n: CpuId| #![trigger cpu_offline_request_child_syscall_result(u1, m1, cpu_id, c, n)]
        cpu_offline_request_child_syscall_result(u1, m1, cpu_id, c, n) == cpu_offline_request_child_syscall_result(u2, m2, cpu_id, c, n) by {
        cpu_offline_request_child_syscall_result_oc(u1, m1, u2, m2, cpu_id, c, n, b);
    };
    assert forall|c: usize, n: CpuId| #![trigger cpu_online_child_syscall_result(u1, m1, cpu_id, c, n)]
        cpu_online_child_syscall_result(u1, m1, cpu_id, c, n) == cpu_online_child_syscall_result(u2, m2, cpu_id, c, n) by {
        cpu_online_child_syscall_result_oc(u1, m1, u2, m2, cpu_id, c, n, b);
    };
    assert forall|iova: VAddr, r: usize| #![trigger iommu_unmap_4k_syscall_result(u1, m1, cpu_id, iova, r)]
        iommu_unmap_4k_syscall_result(u1, m1, cpu_id, iova, r) == iommu_unmap_4k_syscall_result(u2, m2, cpu_id, iova, r) by {
        iommu_unmap_4k_syscall_result_oc(u1, m1, u2, m2, cpu_id, iova, r, b);
    };
    assert forall|c: usize| #![trigger kill_container_syscall_result(u1, m1, cpu_id, c)]
        kill_container_syscall_result(u1, m1, cpu_id, c) == kill_container_syscall_result(u2, m2, cpu_id, c) by {
        kill_container_syscall_result_oc(u1, m1, u2, m2, cpu_id, c, b);
    };
    assert forall|va: VAddr, r: usize, funding: usize, quota: usize, transfer: CpuId, e: Option<EndpointIdx>|
        #![trigger new_container_syscall_result(u1, m1, cpu_id, va, r, funding, quota, transfer, e)]
        new_container_syscall_result(u1, m1, cpu_id, va, r, funding, quota, transfer, e) == new_container_syscall_result(u2, m2, cpu_id, va, r, funding, quota, transfer, e) by {
        new_container_syscall_result_oc(u1, m1, u2, m2, cpu_id, va, r, funding, quota, transfer, e, b);
    };
}

/// The results of the memory and quota calls of a running cpu, for `two_runs_with_equal_domain_steps_implies_equal_results`.
proof fn two_run_running_cpu_memory_call_results_equal(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), steps_in_domain(u1, cpu_id, b), u1.cpu_arr[cpu_id as int].state is Running, domain_view(u1, b) =~~= domain_view(u2, b),
    ensures
        forall|n: usize| #![trigger alloc_thread_quota_4k_syscall_result(u1, cpu_id, n)]
            alloc_thread_quota_4k_syscall_result(u1, cpu_id, n) == alloc_thread_quota_4k_syscall_result(u2, cpu_id, n),
        forall|n: usize| #![trigger alloc_thread_quota_2m_syscall_result(u1, cpu_id, n)]
            alloc_thread_quota_2m_syscall_result(u1, cpu_id, n) == alloc_thread_quota_2m_syscall_result(u2, cpu_id, n),
        forall|n: usize| #![trigger alloc_thread_quota_1g_syscall_result(u1, cpu_id, n)]
            alloc_thread_quota_1g_syscall_result(u1, cpu_id, n) == alloc_thread_quota_1g_syscall_result(u2, cpu_id, n),
        forall|n: usize| #![trigger return_thread_quota_4k_syscall_result(u1, cpu_id, n)]
            return_thread_quota_4k_syscall_result(u1, cpu_id, n) == return_thread_quota_4k_syscall_result(u2, cpu_id, n),
        forall|n: usize| #![trigger return_thread_quota_2m_syscall_result(u1, cpu_id, n)]
            return_thread_quota_2m_syscall_result(u1, cpu_id, n) == return_thread_quota_2m_syscall_result(u2, cpu_id, n),
        forall|n: usize| #![trigger return_thread_quota_1g_syscall_result(u1, cpu_id, n)]
            return_thread_quota_1g_syscall_result(u1, cpu_id, n) == return_thread_quota_1g_syscall_result(u2, cpu_id, n),
        forall|va: VAddr, iova: VAddr, r: usize| #![trigger iommu_map_4k_syscall_result(u1, cpu_id, va, iova, r)]
            iommu_map_4k_syscall_result(u1, cpu_id, va, iova, r) == iommu_map_4k_syscall_result(u2, cpu_id, va, iova, r),
        forall|va: VAddr, r: usize| #![trigger mmap_4k_syscall_result(u1, cpu_id, va, r)] mmap_4k_syscall_result(u1, cpu_id, va, r) == mmap_4k_syscall_result(u2, cpu_id, va, r),
        forall|va: VAddr, r: usize| #![trigger mmap_2m_syscall_result(u1, cpu_id, va, r)] mmap_2m_syscall_result(u1, cpu_id, va, r) == mmap_2m_syscall_result(u2, cpu_id, va, r),
        forall|va: VAddr, r: usize| #![trigger mmap_1g_syscall_result(u1, cpu_id, va, r)] mmap_1g_syscall_result(u1, cpu_id, va, r) == mmap_1g_syscall_result(u2, cpu_id, va, r),
        forall|va: VAddr, r: usize| #![trigger unmap_4k_syscall_result(u1, cpu_id, va, r)] unmap_4k_syscall_result(u1, cpu_id, va, r) == unmap_4k_syscall_result(u2, cpu_id, va, r),
        forall|va: VAddr, r: usize| #![trigger unmap_2m_syscall_result(u1, cpu_id, va, r)] unmap_2m_syscall_result(u1, cpu_id, va, r) == unmap_2m_syscall_result(u2, cpu_id, va, r),
        forall|va: VAddr, r: usize| #![trigger unmap_1g_syscall_result(u1, cpu_id, va, r)] unmap_1g_syscall_result(u1, cpu_id, va, r) == unmap_1g_syscall_result(u2, cpu_id, va, r),
{
    assert forall|n: usize| #![trigger alloc_thread_quota_4k_syscall_result(u1, cpu_id, n)]
        alloc_thread_quota_4k_syscall_result(u1, cpu_id, n) == alloc_thread_quota_4k_syscall_result(u2, cpu_id, n) by { alloc_thread_quota_4k_syscall_result_oc(u1, u2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger alloc_thread_quota_2m_syscall_result(u1, cpu_id, n)]
        alloc_thread_quota_2m_syscall_result(u1, cpu_id, n) == alloc_thread_quota_2m_syscall_result(u2, cpu_id, n) by { alloc_thread_quota_2m_syscall_result_oc(u1, u2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger alloc_thread_quota_1g_syscall_result(u1, cpu_id, n)]
        alloc_thread_quota_1g_syscall_result(u1, cpu_id, n) == alloc_thread_quota_1g_syscall_result(u2, cpu_id, n) by { alloc_thread_quota_1g_syscall_result_oc(u1, u2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger return_thread_quota_4k_syscall_result(u1, cpu_id, n)]
        return_thread_quota_4k_syscall_result(u1, cpu_id, n) == return_thread_quota_4k_syscall_result(u2, cpu_id, n) by { return_thread_quota_4k_syscall_result_oc(u1, u2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger return_thread_quota_2m_syscall_result(u1, cpu_id, n)]
        return_thread_quota_2m_syscall_result(u1, cpu_id, n) == return_thread_quota_2m_syscall_result(u2, cpu_id, n) by { return_thread_quota_2m_syscall_result_oc(u1, u2, cpu_id, n, b); };
    assert forall|n: usize| #![trigger return_thread_quota_1g_syscall_result(u1, cpu_id, n)]
        return_thread_quota_1g_syscall_result(u1, cpu_id, n) == return_thread_quota_1g_syscall_result(u2, cpu_id, n) by { return_thread_quota_1g_syscall_result_oc(u1, u2, cpu_id, n, b); };
    assert forall|va: VAddr, iova: VAddr, r: usize| #![trigger iommu_map_4k_syscall_result(u1, cpu_id, va, iova, r)]
        iommu_map_4k_syscall_result(u1, cpu_id, va, iova, r) == iommu_map_4k_syscall_result(u2, cpu_id, va, iova, r) by { iommu_map_4k_syscall_result_oc(u1, u2, cpu_id, va, iova, r, b); };
    assert forall|va: VAddr, r: usize| #![trigger mmap_4k_syscall_result(u1, cpu_id, va, r)] mmap_4k_syscall_result(u1, cpu_id, va, r) == mmap_4k_syscall_result(u2, cpu_id, va, r) by {
        mmap_4k_syscall_result_oc(u1, u2, cpu_id, va, r, b);
    };
    assert forall|va: VAddr, r: usize| #![trigger mmap_2m_syscall_result(u1, cpu_id, va, r)] mmap_2m_syscall_result(u1, cpu_id, va, r) == mmap_2m_syscall_result(u2, cpu_id, va, r) by {
        mmap_2m_syscall_result_oc(u1, u2, cpu_id, va, r, b);
    };
    assert forall|va: VAddr, r: usize| #![trigger mmap_1g_syscall_result(u1, cpu_id, va, r)] mmap_1g_syscall_result(u1, cpu_id, va, r) == mmap_1g_syscall_result(u2, cpu_id, va, r) by {
        mmap_1g_syscall_result_oc(u1, u2, cpu_id, va, r, b);
    };
    assert forall|va: VAddr, r: usize| #![trigger unmap_4k_syscall_result(u1, cpu_id, va, r)] unmap_4k_syscall_result(u1, cpu_id, va, r) == unmap_4k_syscall_result(u2, cpu_id, va, r) by {
        unmap_4k_syscall_result_oc(u1, u2, cpu_id, va, r, b);
    };
    assert forall|va: VAddr, r: usize| #![trigger unmap_2m_syscall_result(u1, cpu_id, va, r)] unmap_2m_syscall_result(u1, cpu_id, va, r) == unmap_2m_syscall_result(u2, cpu_id, va, r) by {
        unmap_2m_syscall_result_oc(u1, u2, cpu_id, va, r, b);
    };
    assert forall|va: VAddr, r: usize| #![trigger unmap_1g_syscall_result(u1, cpu_id, va, r)] unmap_1g_syscall_result(u1, cpu_id, va, r) == unmap_1g_syscall_result(u2, cpu_id, va, r) by {
        unmap_1g_syscall_result_oc(u1, u2, cpu_id, va, r, b);
    };
}

/// The results of the object, PCI, and IPC entry calls of a running cpu, for `two_runs_with_equal_domain_steps_implies_equal_results`.
proof fn two_run_running_cpu_object_call_results_equal(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr, c1: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), steps_in_domain(u1, cpu_id, b), u1.cpu_arr[cpu_id as int].state is Running, domain_view(u1, b) =~~= domain_view(u2, b),
        domains_disjoint(u1, c1, b),
    ensures
        forall|va: VAddr, r: usize, e: Option<EndpointIdx>, iommu: bool| #![trigger new_process_syscall_result(u1, cpu_id, va, r, e, iommu)]
            new_process_syscall_result(u1, cpu_id, va, r, e, iommu) == new_process_syscall_result(u2, cpu_id, va, r, e, iommu),
        forall|va: VAddr, r: usize| #![trigger new_process_share_pcid_syscall_result(u1, cpu_id, va, r)]
            new_process_share_pcid_syscall_result(u1, cpu_id, va, r) == new_process_share_pcid_syscall_result(u2, cpu_id, va, r),
        forall|e: Option<EndpointIdx>| #![trigger new_thread_syscall_result(u1, cpu_id, e)] new_thread_syscall_result(u1, cpu_id, e) == new_thread_syscall_result(u2, cpu_id, e),
        forall|bus: usize, dev: usize, fun: usize| #![trigger pci_attach_dma_syscall_result(u1, cpu_id, bus, dev, fun)]
            pci_attach_dma_syscall_result(u1, cpu_id, bus, dev, fun) == pci_attach_dma_syscall_result(u2, cpu_id, bus, dev, fun),
        forall|bus: usize, dev: usize, fun: usize| #![trigger pci_claim_syscall_result(u1, cpu_id, bus, dev, fun)]
            pci_claim_syscall_result(u1, cpu_id, bus, dev, fun) == pci_claim_syscall_result(u2, cpu_id, bus, dev, fun),
        forall|slot: usize, index: usize, va: VAddr| #![trigger map_pci_bar_4k_syscall_result(u1, cpu_id, slot, index, va)]
            map_pci_bar_4k_syscall_result(u1, cpu_id, slot, index, va) == map_pci_bar_4k_syscall_result(u2, cpu_id, slot, index, va),
        forall|slot: usize, index: usize, va: VAddr| #![trigger map_pci_bar_2m_syscall_result(u1, cpu_id, slot, index, va)]
            map_pci_bar_2m_syscall_result(u1, cpu_id, slot, index, va) == map_pci_bar_2m_syscall_result(u2, cpu_id, slot, index, va),
        forall|va: VAddr| #![trigger unmap_pci_bar_4k_syscall_result(u1, cpu_id, va)] unmap_pci_bar_4k_syscall_result(u1, cpu_id, va) == unmap_pci_bar_4k_syscall_result(u2, cpu_id, va),
        forall|va: VAddr| #![trigger unmap_pci_bar_2m_syscall_result(u1, cpu_id, va)] unmap_pci_bar_2m_syscall_result(u1, cpu_id, va) == unmap_pci_bar_2m_syscall_result(u2, cpu_id, va),
        caller_pcid_syscall_result(u1, cpu_id) == caller_pcid_syscall_result(u2, cpu_id),
        forall|e: EndpointIdx, w: ThreadState, blocking: bool| #![trigger ipc_entry_result(u1, cpu_id, e, w, blocking)]
            edp_idx_valid(e) && ({
                let peer = u1.edp_mp[u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
                u1.thrd_mp[peer].being_killed == u2.thrd_mp[peer].being_killed
            }) ==> ipc_entry_result(u1, cpu_id, e, w, blocking) == ipc_entry_result(u2, cpu_id, e, w, blocking),
        forall|e: EndpointIdx| #![trigger ipc_reply_and_receive_entry_result(u1, cpu_id, e)]
            edp_idx_valid(e) && ({
                let caller = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].caller->Some_0;
                u1.thrd_mp[caller].being_killed == u2.thrd_mp[caller].being_killed
            }) ==> ipc_reply_and_receive_entry_result(u1, cpu_id, e) == ipc_reply_and_receive_entry_result(u2, cpu_id, e),
{
    assert forall|va: VAddr, r: usize, e: Option<EndpointIdx>, iommu: bool| #![trigger new_process_syscall_result(u1, cpu_id, va, r, e, iommu)]
        new_process_syscall_result(u1, cpu_id, va, r, e, iommu) == new_process_syscall_result(u2, cpu_id, va, r, e, iommu) by { new_process_syscall_result_oc(u1, u2, cpu_id, va, r, e, iommu, b); };
    assert forall|va: VAddr, r: usize| #![trigger new_process_share_pcid_syscall_result(u1, cpu_id, va, r)]
        new_process_share_pcid_syscall_result(u1, cpu_id, va, r) == new_process_share_pcid_syscall_result(u2, cpu_id, va, r) by {
        new_process_share_pcid_syscall_result_oc(u1, u2, cpu_id, va, r, b);
    };
    assert forall|e: Option<EndpointIdx>| #![trigger new_thread_syscall_result(u1, cpu_id, e)] new_thread_syscall_result(u1, cpu_id, e) == new_thread_syscall_result(u2, cpu_id, e) by {
        new_thread_syscall_result_oc(u1, u2, cpu_id, e, b);
    };
    assert forall|bus: usize, dev: usize, fun: usize| #![trigger pci_attach_dma_syscall_result(u1, cpu_id, bus, dev, fun)]
        pci_attach_dma_syscall_result(u1, cpu_id, bus, dev, fun) == pci_attach_dma_syscall_result(u2, cpu_id, bus, dev, fun) by { pci_attach_dma_syscall_result_oc(u1, u2, cpu_id, bus, dev, fun, b); };
    assert forall|bus: usize, dev: usize, fun: usize| #![trigger pci_claim_syscall_result(u1, cpu_id, bus, dev, fun)]
        pci_claim_syscall_result(u1, cpu_id, bus, dev, fun) == pci_claim_syscall_result(u2, cpu_id, bus, dev, fun) by { pci_claim_syscall_result_oc(u1, u2, cpu_id, bus, dev, fun, c1, b); };
    assert forall|slot: usize, index: usize, va: VAddr| #![trigger map_pci_bar_4k_syscall_result(u1, cpu_id, slot, index, va)]
        map_pci_bar_4k_syscall_result(u1, cpu_id, slot, index, va) == map_pci_bar_4k_syscall_result(u2, cpu_id, slot, index, va) by { pci_bar_syscall_results_oc(u1, u2, cpu_id, slot, index, va, b); };
    assert forall|slot: usize, index: usize, va: VAddr| #![trigger map_pci_bar_2m_syscall_result(u1, cpu_id, slot, index, va)]
        map_pci_bar_2m_syscall_result(u1, cpu_id, slot, index, va) == map_pci_bar_2m_syscall_result(u2, cpu_id, slot, index, va) by { pci_bar_syscall_results_oc(u1, u2, cpu_id, slot, index, va, b); };
    assert forall|va: VAddr| #![trigger unmap_pci_bar_4k_syscall_result(u1, cpu_id, va)] unmap_pci_bar_4k_syscall_result(u1, cpu_id, va) == unmap_pci_bar_4k_syscall_result(u2, cpu_id, va) by {
        pci_bar_syscall_results_oc(u1, u2, cpu_id, 0, 0, va, b);
    };
    assert forall|va: VAddr| #![trigger unmap_pci_bar_2m_syscall_result(u1, cpu_id, va)] unmap_pci_bar_2m_syscall_result(u1, cpu_id, va) == unmap_pci_bar_2m_syscall_result(u2, cpu_id, va) by {
        pci_bar_syscall_results_oc(u1, u2, cpu_id, 0, 0, va, b);
    };
    caller_pcid_result_oc(u1, u2, cpu_id, b);
    assert forall|e: EndpointIdx, w: ThreadState, blocking: bool| #![trigger ipc_entry_result(u1, cpu_id, e, w, blocking)]
        edp_idx_valid(e) && ({
            let peer = u1.edp_mp[u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
            u1.thrd_mp[peer].being_killed == u2.thrd_mp[peer].being_killed
        }) implies ipc_entry_result(u1, cpu_id, e, w, blocking) == ipc_entry_result(u2, cpu_id, e, w, blocking) by { ipc_entry_result_oc(u1, u2, cpu_id, e, w, blocking, b); };
    assert forall|e: EndpointIdx| #![trigger ipc_reply_and_receive_entry_result(u1, cpu_id, e)]
        edp_idx_valid(e) && ({
            let caller = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].caller->Some_0;
            u1.thrd_mp[caller].being_killed == u2.thrd_mp[caller].being_killed
        }) implies ipc_reply_and_receive_entry_result(u1, cpu_id, e) == ipc_reply_and_receive_entry_result(u2, cpu_id, e) by { ipc_reply_entry_result_oc(u1, u2, cpu_id, e, b); };
}

/// The results of the scheduling, cpu, process kill, and thread exit calls, for `two_runs_with_equal_domain_steps_implies_equal_results`.
proof fn two_run_scheduling_call_results_equal(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u1), u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
    ensures
        forall|n: CpuId| #![trigger cpu_offline_request_syscall_result(u1, cpu_id, n)]
            cpu_offline_request_syscall_result(u1, cpu_id, n) == cpu_offline_request_syscall_result(u2, cpu_id, n),
        forall|n: CpuId| #![trigger cpu_online_syscall_result(u1, cpu_id, n)] cpu_online_syscall_result(u1, cpu_id, n) == cpu_online_syscall_result(u2, cpu_id, n),
        forall|c: usize| #![trigger kill_process_syscall_result(u1, cpu_id, c)] kill_process_syscall_result(u1, cpu_id, c) == kill_process_syscall_result(u2, cpu_id, c),
        thread_exit_syscall_result(u1, cpu_id) == thread_exit_syscall_result(u2, cpu_id),
        rebalance_pull_syscall_result(u1, cpu_id) == rebalance_pull_syscall_result(u2, cpu_id),
        schedule_syscall_result(u1, cpu_id) == schedule_syscall_result(u2, cpu_id),
        cpu_offline_check_syscall_result(u1, cpu_id) == cpu_offline_check_syscall_result(u2, cpu_id),
{
    assert forall|n: CpuId| #![trigger cpu_offline_request_syscall_result(u1, cpu_id, n)]
        cpu_offline_request_syscall_result(u1, cpu_id, n) == cpu_offline_request_syscall_result(u2, cpu_id, n) by { cpu_offline_request_syscall_result_oc(u1, u2, cpu_id, n, b); };
    assert forall|n: CpuId| #![trigger cpu_online_syscall_result(u1, cpu_id, n)] cpu_online_syscall_result(u1, cpu_id, n) == cpu_online_syscall_result(u2, cpu_id, n) by {
        cpu_online_syscall_result_oc(u1, u2, cpu_id, n, b);
    };
    assert forall|c: usize| #![trigger kill_process_syscall_result(u1, cpu_id, c)] kill_process_syscall_result(u1, cpu_id, c) == kill_process_syscall_result(u2, cpu_id, c) by {
        kill_process_syscall_result_oc(u1, u2, cpu_id, c, b);
    };
    thread_exit_syscall_result_oc(u1, u2, cpu_id, b);
    rebalance_pull_syscall_result_oc(u1, u2, cpu_id, b);
    schedule_syscall_result_oc(u1, u2, cpu_id, b); cpu_offline_check_result_oc(u1, u2, cpu_id, b);
}

/// The results of the IPC steps that read peer-side objects, for `two_runs_with_equal_domain_steps_implies_equal_results`.
proof fn two_run_ipc_peer_call_results_equal(u1: KernelU, u2: KernelU, cpu_id: CpuId, b: RwLockContainerPtr)
    requires kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2), steps_in_domain(u1, cpu_id, b), domain_view(u1, b) =~~= domain_view(u2, b),
    ensures
        forall|e: EndpointIdx| #![trigger ipc_accept_call_result(u1, cpu_id, e)]
            ipc_accept_call_step_pre(u1, cpu_id, e) && ({
                let peer = u1.edp_mp[u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
                u1.thrd_mp[peer].ipc_payload == u2.thrd_mp[peer].ipc_payload
            }) ==> ipc_accept_call_result(u1, cpu_id, e) == ipc_accept_call_result(u2, cpu_id, e),
        forall|e: EndpointIdx, w: ThreadState, payload: IpcPayload| #![trigger ipc_rendezvous_result(u1, cpu_id, e, w, payload)]
            ipc_rendezvous_step_pre(u1, cpu_id, e, w, payload) && ({
                let peer = u1.edp_mp[u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
                let sent = if w is SENDING { payload } else { u1.thrd_mp[peer].ipc_payload };
                &&& u1.thrd_mp[peer] == u2.thrd_mp[peer]
                &&& sent matches IpcPayload::Cpu { cpu_id: transfer } ==> u1.cpu_arr[transfer as int] == u2.cpu_arr[transfer as int]
                &&& sent is Pci ==> u1.prc_mp[u1.thrd_mp[peer].owning_prc] == u2.prc_mp[u1.thrd_mp[peer].owning_prc]
            }) ==> ipc_rendezvous_result(u1, cpu_id, e, w, payload) == ipc_rendezvous_result(u2, cpu_id, e, w, payload),
        ipc_endpoint_exit_step_pre(u1, cpu_id) && ({
            let progress = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0;
            let peer = u1.thrd_mp[progress->IpcEndpoint_peer];
            let source_endpoint = peer.edp_descriptors[peer.ipc_payload->Endpoint_edp_idx as int]->Some_0;
            &&& peer == u2.thrd_mp[progress->IpcEndpoint_peer]
            &&& progress->IpcEndpoint_caller_sends ==> u1.ctn_mp[peer.owning_ctn] == u2.ctn_mp[peer.owning_ctn]
            &&& !progress->IpcEndpoint_caller_sends ==> u1.edp_mp[source_endpoint] == u2.edp_mp[source_endpoint]
        }) ==> ipc_endpoint_finish_result(u1, cpu_id) == ipc_endpoint_finish_result(u2, cpu_id),
        forall|e: EndpointIdx| #![trigger ipc_pages_check_step_pre(u1, cpu_id, e)]
            ipc_pages_check_step_pre(u1, cpu_id, e) && ({
                let peer_ptr = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->IpcPages_peer;
                let peer = u1.thrd_mp[peer_ptr];
                &&& u2.thrd_mp.dom().contains(peer_ptr) && peer == u2.thrd_mp[peer_ptr]
                &&& u1.prc_mp[peer.owning_prc] == u2.prc_mp[peer.owning_prc]
                &&& u1.ctn_mp[peer.owning_ctn] == u2.ctn_mp[peer.owning_ctn]
            }) ==> ipc_pages_check_result(u1, cpu_id) == ipc_pages_check_result(u2, cpu_id),
{
    assert forall|e: EndpointIdx| #![trigger ipc_accept_call_result(u1, cpu_id, e)]
        ipc_accept_call_step_pre(u1, cpu_id, e) && ({
            let peer = u1.edp_mp[u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
            u1.thrd_mp[peer].ipc_payload == u2.thrd_mp[peer].ipc_payload
        }) implies ipc_accept_call_result(u1, cpu_id, e) == ipc_accept_call_result(u2, cpu_id, e) by { ipc_accept_call_result_oc(u1, u2, cpu_id, e, b); };
    assert forall|e: EndpointIdx, w: ThreadState, payload: IpcPayload| #![trigger ipc_rendezvous_result(u1, cpu_id, e, w, payload)]
        ipc_rendezvous_step_pre(u1, cpu_id, e, w, payload) && ({
            let peer = u1.edp_mp[u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].edp_descriptors[e as int]->Some_0].queue[0];
            let sent = if w is SENDING { payload } else { u1.thrd_mp[peer].ipc_payload };
            &&& u1.thrd_mp[peer] == u2.thrd_mp[peer]
            &&& sent matches IpcPayload::Cpu { cpu_id: transfer } ==> u1.cpu_arr[transfer as int] == u2.cpu_arr[transfer as int]
            &&& sent is Pci ==> u1.prc_mp[u1.thrd_mp[peer].owning_prc] == u2.prc_mp[u1.thrd_mp[peer].owning_prc]
        }) implies ipc_rendezvous_result(u1, cpu_id, e, w, payload) == ipc_rendezvous_result(u2, cpu_id, e, w, payload) by {
        ipc_rendezvous_result_oc(u1, u2, cpu_id, e, w, payload, b);
    };
    if ipc_endpoint_exit_step_pre(u1, cpu_id) && ({
        let progress = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0;
        let peer = u1.thrd_mp[progress->IpcEndpoint_peer];
        let source_endpoint = peer.edp_descriptors[peer.ipc_payload->Endpoint_edp_idx as int]->Some_0;
        &&& peer == u2.thrd_mp[progress->IpcEndpoint_peer]
        &&& progress->IpcEndpoint_caller_sends ==> u1.ctn_mp[peer.owning_ctn] == u2.ctn_mp[peer.owning_ctn]
        &&& !progress->IpcEndpoint_caller_sends ==> u1.edp_mp[source_endpoint] == u2.edp_mp[source_endpoint]
    }) { ipc_endpoint_finish_result_oc(u1, u2, cpu_id, b); }
    assert forall|e: EndpointIdx| #![trigger ipc_pages_check_step_pre(u1, cpu_id, e)]
        ipc_pages_check_step_pre(u1, cpu_id, e) && ({
            let peer_ptr = u1.thrd_mp[u1.cpu_arr[cpu_id as int].current_thrd->Some_0].syscall_progress->Some_0->IpcPages_peer;
            let peer = u1.thrd_mp[peer_ptr];
            &&& u2.thrd_mp.dom().contains(peer_ptr) && peer == u2.thrd_mp[peer_ptr]
            &&& u1.prc_mp[peer.owning_prc] == u2.prc_mp[peer.owning_prc]
            &&& u1.ctn_mp[peer.owning_ctn] == u2.ctn_mp[peer.owning_ctn]
        }) implies ipc_pages_check_result(u1, cpu_id) == ipc_pages_check_result(u2, cpu_id) by { ipc_pages_check_result_oc(u1, u2, cpu_id, e, b); };
}
} // verus!
