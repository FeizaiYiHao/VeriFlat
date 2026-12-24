use vstd::prelude::*;
use crate::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_alloc_quota_spec::*, syscall_alloc_quota_1g_spec::*};
use veriflat_syscall_merge_2m::syscall_merge_2m::syscall_merge_2m_spec::*;
use veriflat_syscall_split_2m::syscall_split_2m::syscall_split_2m_spec::*;

verus! {
/// The open choice of a step of this family (`step_choice`); `StepChoice::None` for every other label.
pub open spec fn alloc_quota_step_choice(label: StepLabel, old_u: KernelU, new_u: KernelU, cpu_id: CpuId, b: RwLockContainerPtr) -> StepChoice {
    match label {
        StepLabel::Merge2m | StepLabel::Split2m => StepChoice::Held(new_u.cpu_arr[cpu_id as int].lock_state is WriteLocked),
        _ => StepChoice::None,
    }
}

/// The objects outside the stepping cpu's domain that a step of this family reads, equal in `u1` and `u2` (`peer_objects_agree`);
/// true for every other label.
pub open spec fn alloc_quota_peer_objects_agree(label: StepLabel, u1: KernelU, u2: KernelU, cpu_id: CpuId) -> bool {
    match label {
        _ => true,
    }
}

/// Moving 4K quota from the container of a cpu of `a` to its running process leaves the view of `b`
/// unchanged.
pub proof fn alloc_quota_4k_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_quota_4k_step_pre(old_u, cpu_id, alloc_amount),
        alloc_quota_4k_step(old_u, new_u, cpu_id, alloc_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 4K quota allocation, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn alloc_quota_4k_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        alloc_quota_4k_step_pre(u1, cpu_id, alloc_amount), alloc_quota_4k_step(u1, n1, cpu_id, alloc_amount),
        alloc_quota_4k_step_pre(u2, cpu_id, alloc_amount), alloc_quota_4k_step(u2, n2, cpu_id, alloc_amount),
        step_choice(StepLabel::AllocQuota4k { alloc_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::AllocQuota4k { alloc_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::AllocQuota4k { alloc_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let c = v.containers[cpu.owning_ctn];
        let p = v.processes[cpu.current_prc->Some_0];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, quota_4k: (c.quota_4k - alloc_amount) as usize, ..c }),
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_4k: (p.quota_4k + alloc_amount) as usize, ..p }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `alloc_quota_4k_step_lr` preserves isolation.
pub proof fn alloc_quota_4k_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_quota_4k_step_pre(old_u, cpu_id, alloc_amount),
        alloc_quota_4k_step(old_u, new_u, cpu_id, alloc_amount),
    ensures isolated(new_u, a, b),
{
    reveal(alloc_quota_4k_step_pre); reveal(kernel_u_container2process_quota_4k_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K quota allocation result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`,
/// the state its second section starts from, in which the cpu still runs the same process of the same container.
pub proof fn alloc_quota_4k_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures alloc_quota_4k_syscall_result(u1, m1, cpu_id, alloc_amount) == alloc_quota_4k_syscall_result(u2, m2, cpu_id, alloc_amount),
{
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])) by { reveal(kernel_u_cpu_ownership_wf); };
    if u1.cpu_arr[cpu_id as int].state is Running {
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let cpu = u1.cpu_arr[cpu_id as int];
            &&& v1.cpus[cpu_id as int] == Some(cpu)
            &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
            &&& v1.containers.dom().contains(cpu.owning_ctn) && v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
            &&& w1.processes.dom().contains(cpu.current_prc->Some_0) && w1.processes[cpu.current_prc->Some_0] == w2.processes[cpu.current_prc->Some_0]
            &&& w1.containers.dom().contains(cpu.owning_ctn) && w1.containers[cpu.owning_ctn] == w2.containers[cpu.owning_ctn]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
    }
}

/// Moving 4K quota from the running process of a cpu of `a` to its running thread leaves the view of `b`
/// unchanged.
pub proof fn alloc_thread_quota_4k_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_thread_quota_4k_step_pre(old_u, cpu_id, alloc_amount),
        alloc_thread_quota_4k_step(old_u, new_u, cpu_id, alloc_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_process2thread_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same thread 4K quota allocation, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn alloc_thread_quota_4k_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        alloc_thread_quota_4k_step_pre(u1, cpu_id, alloc_amount), alloc_thread_quota_4k_step(u1, n1, cpu_id, alloc_amount),
        alloc_thread_quota_4k_step_pre(u2, cpu_id, alloc_amount), alloc_thread_quota_4k_step(u2, n2, cpu_id, alloc_amount),
        step_choice(StepLabel::AllocThreadQuota4k { alloc_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::AllocThreadQuota4k { alloc_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::AllocThreadQuota4k { alloc_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let p = v.processes[cpu.current_prc->Some_0];
        let t = v.threads[cpu.current_thrd->Some_0];
        DomainView {
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_4k: (p.quota_4k - alloc_amount) as usize, ..p }),
            threads: v.threads.insert(cpu.current_thrd->Some_0, ThreadU { quota_4k: (t.quota_4k + alloc_amount) as usize, ..t }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_process2thread_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_process2thread_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `alloc_thread_quota_4k_step_lr` preserves isolation.
pub proof fn alloc_thread_quota_4k_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_thread_quota_4k_step_pre(old_u, cpu_id, alloc_amount),
        alloc_thread_quota_4k_step(old_u, new_u, cpu_id, alloc_amount),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_process2thread_quota_4k_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The thread 4K quota allocation result of a running cpu of `b` reads only the view of `b`.
pub proof fn alloc_thread_quota_4k_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures alloc_thread_quota_4k_syscall_result(u1, cpu_id, alloc_amount) == alloc_thread_quota_4k_syscall_result(u2, cpu_id, alloc_amount),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// Moving 2M quota from the container of a cpu of `a` to its running process leaves the view of `b`
/// unchanged.
pub proof fn alloc_quota_2m_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_quota_2m_step_pre(old_u, cpu_id, alloc_amount),
        alloc_quota_2m_step(old_u, new_u, cpu_id, alloc_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 2M quota allocation, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn alloc_quota_2m_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        alloc_quota_2m_step_pre(u1, cpu_id, alloc_amount), alloc_quota_2m_step(u1, n1, cpu_id, alloc_amount),
        alloc_quota_2m_step_pre(u2, cpu_id, alloc_amount), alloc_quota_2m_step(u2, n2, cpu_id, alloc_amount),
        step_choice(StepLabel::AllocQuota2m { alloc_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::AllocQuota2m { alloc_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::AllocQuota2m { alloc_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let c = v.containers[cpu.owning_ctn];
        let p = v.processes[cpu.current_prc->Some_0];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, quota_2m: (c.quota_2m - alloc_amount) as usize, ..c }),
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_2m: (p.quota_2m + alloc_amount) as usize, ..p }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `alloc_quota_2m_step_lr` preserves isolation.
pub proof fn alloc_quota_2m_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_quota_2m_step_pre(old_u, cpu_id, alloc_amount),
        alloc_quota_2m_step(old_u, new_u, cpu_id, alloc_amount),
    ensures isolated(new_u, a, b),
{
    reveal(alloc_quota_2m_step_pre); reveal(kernel_u_container2process_quota_2m_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 2M quota allocation result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`,
/// the state its second section starts from, in which the cpu still runs the same process of the same container.
pub proof fn alloc_quota_2m_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures alloc_quota_2m_syscall_result(u1, m1, cpu_id, alloc_amount) == alloc_quota_2m_syscall_result(u2, m2, cpu_id, alloc_amount),
{
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])) by { reveal(kernel_u_cpu_ownership_wf); };
    if u1.cpu_arr[cpu_id as int].state is Running {
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let cpu = u1.cpu_arr[cpu_id as int];
            &&& v1.cpus[cpu_id as int] == Some(cpu)
            &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
            &&& v1.containers.dom().contains(cpu.owning_ctn) && v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
            &&& w1.processes.dom().contains(cpu.current_prc->Some_0) && w1.processes[cpu.current_prc->Some_0] == w2.processes[cpu.current_prc->Some_0]
            &&& w1.containers.dom().contains(cpu.owning_ctn) && w1.containers[cpu.owning_ctn] == w2.containers[cpu.owning_ctn]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
    }
}

/// Moving 2M quota from the running process of a cpu of `a` to its running thread leaves the view of `b`
/// unchanged.
pub proof fn alloc_thread_quota_2m_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_thread_quota_2m_step_pre(old_u, cpu_id, alloc_amount),
        alloc_thread_quota_2m_step(old_u, new_u, cpu_id, alloc_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_process2thread_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same thread 2M quota allocation, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn alloc_thread_quota_2m_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        alloc_thread_quota_2m_step_pre(u1, cpu_id, alloc_amount), alloc_thread_quota_2m_step(u1, n1, cpu_id, alloc_amount),
        alloc_thread_quota_2m_step_pre(u2, cpu_id, alloc_amount), alloc_thread_quota_2m_step(u2, n2, cpu_id, alloc_amount),
        step_choice(StepLabel::AllocThreadQuota2m { alloc_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::AllocThreadQuota2m { alloc_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::AllocThreadQuota2m { alloc_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let p = v.processes[cpu.current_prc->Some_0];
        let t = v.threads[cpu.current_thrd->Some_0];
        DomainView {
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_2m: (p.quota_2m - alloc_amount) as usize, ..p }),
            threads: v.threads.insert(cpu.current_thrd->Some_0, ThreadU { quota_2m: (t.quota_2m + alloc_amount) as usize, ..t }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_process2thread_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_process2thread_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `alloc_thread_quota_2m_step_lr` preserves isolation.
pub proof fn alloc_thread_quota_2m_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_thread_quota_2m_step_pre(old_u, cpu_id, alloc_amount),
        alloc_thread_quota_2m_step(old_u, new_u, cpu_id, alloc_amount),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_process2thread_quota_2m_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The thread 2M quota allocation result of a running cpu of `b` reads only the view of `b`.
pub proof fn alloc_thread_quota_2m_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures alloc_thread_quota_2m_syscall_result(u1, cpu_id, alloc_amount) == alloc_thread_quota_2m_syscall_result(u2, cpu_id, alloc_amount),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// Moving 1G quota from the container of a cpu of `a` to its running process leaves the view of `b`
/// unchanged.
pub proof fn alloc_quota_1g_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_quota_1g_step_pre(old_u, cpu_id, alloc_amount),
        alloc_quota_1g_step(old_u, new_u, cpu_id, alloc_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 1G quota allocation, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn alloc_quota_1g_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        alloc_quota_1g_step_pre(u1, cpu_id, alloc_amount), alloc_quota_1g_step(u1, n1, cpu_id, alloc_amount),
        alloc_quota_1g_step_pre(u2, cpu_id, alloc_amount), alloc_quota_1g_step(u2, n2, cpu_id, alloc_amount),
        step_choice(StepLabel::AllocQuota1g { alloc_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::AllocQuota1g { alloc_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::AllocQuota1g { alloc_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let c = v.containers[cpu.owning_ctn];
        let p = v.processes[cpu.current_prc->Some_0];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, quota_1g: (c.quota_1g - alloc_amount) as usize, ..c }),
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_1g: (p.quota_1g + alloc_amount) as usize, ..p }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `alloc_quota_1g_step_lr` preserves isolation.
pub proof fn alloc_quota_1g_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_quota_1g_step_pre(old_u, cpu_id, alloc_amount),
        alloc_quota_1g_step(old_u, new_u, cpu_id, alloc_amount),
    ensures isolated(new_u, a, b),
{
    reveal(alloc_quota_1g_step_pre); reveal(kernel_u_container2process_quota_1g_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 1G quota allocation result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`,
/// the state its second section starts from, in which the cpu still runs the same process of the same container.
pub proof fn alloc_quota_1g_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(m1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running ==> {
            &&& m1.cpu_arr[cpu_id as int].state is Running && steps_in_domain(m1, cpu_id, b)
            &&& m1.cpu_arr[cpu_id as int].owning_ctn == u1.cpu_arr[cpu_id as int].owning_ctn
            &&& m1.cpu_arr[cpu_id as int].current_prc == u1.cpu_arr[cpu_id as int].current_prc
        },
        domain_view(u1, b) =~~= domain_view(u2, b),
        domain_view(m1, b) =~~= domain_view(m2, b),
    ensures alloc_quota_1g_syscall_result(u1, m1, cpu_id, alloc_amount) == alloc_quota_1g_syscall_result(u2, m2, cpu_id, alloc_amount),
{
    assert(domain_view(u1, b).cpus[cpu_id as int] == Some(u1.cpu_arr[cpu_id as int])) by { reveal(kernel_u_cpu_ownership_wf); };
    if u1.cpu_arr[cpu_id as int].state is Running {
        assert({
            let v1 = domain_view(u1, b);
            let v2 = domain_view(u2, b);
            let w1 = domain_view(m1, b);
            let w2 = domain_view(m2, b);
            let cpu = u1.cpu_arr[cpu_id as int];
            &&& v1.cpus[cpu_id as int] == Some(cpu)
            &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
            &&& v1.containers.dom().contains(cpu.owning_ctn) && v1.containers[cpu.owning_ctn] == v2.containers[cpu.owning_ctn]
            &&& w1.processes.dom().contains(cpu.current_prc->Some_0) && w1.processes[cpu.current_prc->Some_0] == w2.processes[cpu.current_prc->Some_0]
            &&& w1.containers.dom().contains(cpu.owning_ctn) && w1.containers[cpu.owning_ctn] == w2.containers[cpu.owning_ctn]
        }) by { reveal(kernel_u_cpu_ownership_wf); };
    }
}

/// Moving 1G quota from the running process of a cpu of `a` to its running thread leaves the view of `b`
/// unchanged.
pub proof fn alloc_thread_quota_1g_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_thread_quota_1g_step_pre(old_u, cpu_id, alloc_amount),
        alloc_thread_quota_1g_step(old_u, new_u, cpu_id, alloc_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_process2thread_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same thread 1G quota allocation, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn alloc_thread_quota_1g_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        alloc_thread_quota_1g_step_pre(u1, cpu_id, alloc_amount), alloc_thread_quota_1g_step(u1, n1, cpu_id, alloc_amount),
        alloc_thread_quota_1g_step_pre(u2, cpu_id, alloc_amount), alloc_thread_quota_1g_step(u2, n2, cpu_id, alloc_amount),
        step_choice(StepLabel::AllocThreadQuota1g { alloc_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::AllocThreadQuota1g { alloc_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::AllocThreadQuota1g { alloc_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let p = v.processes[cpu.current_prc->Some_0];
        let t = v.threads[cpu.current_thrd->Some_0];
        DomainView {
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_1g: (p.quota_1g - alloc_amount) as usize, ..p }),
            threads: v.threads.insert(cpu.current_thrd->Some_0, ThreadU { quota_1g: (t.quota_1g + alloc_amount) as usize, ..t }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_process2thread_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_process2thread_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `alloc_thread_quota_1g_step_lr` preserves isolation.
pub proof fn alloc_thread_quota_1g_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, alloc_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        alloc_thread_quota_1g_step_pre(old_u, cpu_id, alloc_amount),
        alloc_thread_quota_1g_step(old_u, new_u, cpu_id, alloc_amount),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_process2thread_quota_1g_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The thread 1G quota allocation result of a running cpu of `b` reads only the view of `b`.
pub proof fn alloc_thread_quota_1g_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, alloc_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures alloc_thread_quota_1g_syscall_result(u1, cpu_id, alloc_amount) == alloc_thread_quota_1g_syscall_result(u2, cpu_id, alloc_amount),
{
    assert({
        let v1 = domain_view(u1, b);
        let v2 = domain_view(u2, b);
        let cpu = u1.cpu_arr[cpu_id as int];
        &&& v1.cpus[cpu_id as int] == Some(cpu)
        &&& v1.processes.dom().contains(cpu.current_prc->Some_0) && v1.processes[cpu.current_prc->Some_0] == v2.processes[cpu.current_prc->Some_0]
        &&& v1.threads.dom().contains(cpu.current_thrd->Some_0) && v1.threads[cpu.current_thrd->Some_0] == v2.threads[cpu.current_thrd->Some_0]
    }) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M merge step, taken by a cpu of `b` in both states and keeping or releasing the cpu alike,
/// give equal views of `b` afterwards.
pub proof fn merge_2m_steps_from_equal_views_and_held_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        merge_2m_step_pre(u1, cpu_id), merge_2m_step(u1, n1, cpu_id),
        merge_2m_step_pre(u2, cpu_id), merge_2m_step(u2, n2, cpu_id),
        step_choice(StepLabel::Merge2m, u1, n1, cpu_id, b) == step_choice(StepLabel::Merge2m, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Merge2m, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let lock = if choice->Held_0 { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: lock, op: if choice->Held_0 { CpuOpState::InStep } else { CpuOpState::Trap }, ..cpu })),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: lock, quota_4k: (thread.quota_4k - 512) as usize, quota_2m: (thread.quota_2m + 1) as usize, ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::Merge2m, u1, n1, cpu_id, b))) by { reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::Merge2m, u2, n2, cpu_id, b))) by { reveal(kernel_u_cpu_ownership_wf); };
}

/// Equal views of `b` and the same 2M split step, taken by a cpu of `b` in both states and keeping or releasing the cpu alike,
/// give equal views of `b` afterwards.
pub proof fn split_2m_steps_from_equal_views_and_held_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        split_2m_step_pre(u1, cpu_id), split_2m_step(u1, n1, cpu_id),
        split_2m_step_pre(u2, cpu_id), split_2m_step(u2, n2, cpu_id),
        step_choice(StepLabel::Split2m, u1, n1, cpu_id, b) == step_choice(StepLabel::Split2m, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::Split2m, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView, choice: StepChoice| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let thrd_ptr = cpu.current_thrd->Some_0;
        let thread = v.threads[thrd_ptr];
        let lock = if choice->Held_0 { LockStateU::WriteLocked { writer: cpu_id } } else { LockStateU::Unlocked };
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: lock, op: if choice->Held_0 { CpuOpState::InStep } else { CpuOpState::Trap }, ..cpu })),
            threads: v.threads.insert(thrd_ptr, ThreadU { lock_state: lock, quota_4k: (thread.quota_4k + 512) as usize, quota_2m: (thread.quota_2m - 1) as usize, ..thread }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b), step_choice(StepLabel::Split2m, u1, n1, cpu_id, b))) by { reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b), step_choice(StepLabel::Split2m, u2, n2, cpu_id, b))) by { reveal(kernel_u_cpu_ownership_wf); };
}
} // verus!
