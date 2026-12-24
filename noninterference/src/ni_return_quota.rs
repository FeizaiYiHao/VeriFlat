use vstd::prelude::*;
use crate::*;
use veriflat_syscall_alloc_quota::syscall_alloc_quota::{syscall_return_quota_spec::*, syscall_return_quota_1g_spec::*};

verus! {
/// Moving 4K quota from the running process of a cpu of `a` back to its container leaves the view of `b`
/// unchanged.
pub proof fn return_quota_4k_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_quota_4k_step_pre(old_u, cpu_id, return_amount),
        return_quota_4k_step(old_u, new_u, cpu_id, return_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 4K quota return, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn return_quota_4k_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        return_quota_4k_step_pre(u1, cpu_id, return_amount), return_quota_4k_step(u1, n1, cpu_id, return_amount),
        return_quota_4k_step_pre(u2, cpu_id, return_amount), return_quota_4k_step(u2, n2, cpu_id, return_amount),
        step_choice(StepLabel::ReturnQuota4k { return_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::ReturnQuota4k { return_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ReturnQuota4k { return_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let c = v.containers[cpu.owning_ctn];
        let p = v.processes[cpu.current_prc->Some_0];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, quota_4k: (c.quota_4k + return_amount) as usize, ..c }),
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_4k: (p.quota_4k - return_amount) as usize, ..p }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `return_quota_4k_step_lr` preserves isolation.
pub proof fn return_quota_4k_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_quota_4k_step_pre(old_u, cpu_id, return_amount),
        return_quota_4k_step(old_u, new_u, cpu_id, return_amount),
    ensures isolated(new_u, a, b),
{
    reveal(return_quota_4k_step_pre); reveal(kernel_u_process2container_quota_4k_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 4K quota return result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`,
/// the state its second section starts from, in which the cpu still runs the same process of the same container.
pub proof fn return_quota_4k_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, return_amount: usize, b: RwLockContainerPtr)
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
    ensures return_quota_4k_syscall_result(u1, m1, cpu_id, return_amount) == return_quota_4k_syscall_result(u2, m2, cpu_id, return_amount),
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

/// Moving 4K quota from the running thread of a cpu of `a` back to its process leaves the view of `b`
/// unchanged.
pub proof fn return_thread_quota_4k_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_thread_quota_4k_step_pre(old_u, cpu_id, return_amount),
        return_thread_quota_4k_step(old_u, new_u, cpu_id, return_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_thread2process_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same thread 4K quota return, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn return_thread_quota_4k_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        return_thread_quota_4k_step_pre(u1, cpu_id, return_amount), return_thread_quota_4k_step(u1, n1, cpu_id, return_amount),
        return_thread_quota_4k_step_pre(u2, cpu_id, return_amount), return_thread_quota_4k_step(u2, n2, cpu_id, return_amount),
        step_choice(StepLabel::ReturnThreadQuota4k { return_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::ReturnThreadQuota4k { return_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ReturnThreadQuota4k { return_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let p = v.processes[cpu.current_prc->Some_0];
        let t = v.threads[cpu.current_thrd->Some_0];
        DomainView {
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_4k: (p.quota_4k + return_amount) as usize, ..p }),
            threads: v.threads.insert(cpu.current_thrd->Some_0, ThreadU { quota_4k: (t.quota_4k - return_amount) as usize, ..t }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_thread2process_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_thread2process_quota_4k_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `return_thread_quota_4k_step_lr` preserves isolation.
pub proof fn return_thread_quota_4k_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_thread_quota_4k_step_pre(old_u, cpu_id, return_amount),
        return_thread_quota_4k_step(old_u, new_u, cpu_id, return_amount),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_thread2process_quota_4k_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The thread 4K quota return result of a running cpu of `b` reads only the view of `b`.
pub proof fn return_thread_quota_4k_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures return_thread_quota_4k_syscall_result(u1, cpu_id, return_amount) == return_thread_quota_4k_syscall_result(u2, cpu_id, return_amount),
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

/// Moving 2M quota from the running process of a cpu of `a` back to its container leaves the view of `b`
/// unchanged.
pub proof fn return_quota_2m_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_quota_2m_step_pre(old_u, cpu_id, return_amount),
        return_quota_2m_step(old_u, new_u, cpu_id, return_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 2M quota return, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn return_quota_2m_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        return_quota_2m_step_pre(u1, cpu_id, return_amount), return_quota_2m_step(u1, n1, cpu_id, return_amount),
        return_quota_2m_step_pre(u2, cpu_id, return_amount), return_quota_2m_step(u2, n2, cpu_id, return_amount),
        step_choice(StepLabel::ReturnQuota2m { return_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::ReturnQuota2m { return_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ReturnQuota2m { return_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let c = v.containers[cpu.owning_ctn];
        let p = v.processes[cpu.current_prc->Some_0];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, quota_2m: (c.quota_2m + return_amount) as usize, ..c }),
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_2m: (p.quota_2m - return_amount) as usize, ..p }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `return_quota_2m_step_lr` preserves isolation.
pub proof fn return_quota_2m_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_quota_2m_step_pre(old_u, cpu_id, return_amount),
        return_quota_2m_step(old_u, new_u, cpu_id, return_amount),
    ensures isolated(new_u, a, b),
{
    reveal(return_quota_2m_step_pre); reveal(kernel_u_process2container_quota_2m_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 2M quota return result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`,
/// the state its second section starts from, in which the cpu still runs the same process of the same container.
pub proof fn return_quota_2m_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, return_amount: usize, b: RwLockContainerPtr)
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
    ensures return_quota_2m_syscall_result(u1, m1, cpu_id, return_amount) == return_quota_2m_syscall_result(u2, m2, cpu_id, return_amount),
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

/// Moving 2M quota from the running thread of a cpu of `a` back to its process leaves the view of `b`
/// unchanged.
pub proof fn return_thread_quota_2m_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_thread_quota_2m_step_pre(old_u, cpu_id, return_amount),
        return_thread_quota_2m_step(old_u, new_u, cpu_id, return_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_thread2process_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same thread 2M quota return, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn return_thread_quota_2m_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        return_thread_quota_2m_step_pre(u1, cpu_id, return_amount), return_thread_quota_2m_step(u1, n1, cpu_id, return_amount),
        return_thread_quota_2m_step_pre(u2, cpu_id, return_amount), return_thread_quota_2m_step(u2, n2, cpu_id, return_amount),
        step_choice(StepLabel::ReturnThreadQuota2m { return_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::ReturnThreadQuota2m { return_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ReturnThreadQuota2m { return_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let p = v.processes[cpu.current_prc->Some_0];
        let t = v.threads[cpu.current_thrd->Some_0];
        DomainView {
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_2m: (p.quota_2m + return_amount) as usize, ..p }),
            threads: v.threads.insert(cpu.current_thrd->Some_0, ThreadU { quota_2m: (t.quota_2m - return_amount) as usize, ..t }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_thread2process_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_thread2process_quota_2m_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `return_thread_quota_2m_step_lr` preserves isolation.
pub proof fn return_thread_quota_2m_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_thread_quota_2m_step_pre(old_u, cpu_id, return_amount),
        return_thread_quota_2m_step(old_u, new_u, cpu_id, return_amount),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_thread2process_quota_2m_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The thread 2M quota return result of a running cpu of `b` reads only the view of `b`.
pub proof fn return_thread_quota_2m_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures return_thread_quota_2m_syscall_result(u1, cpu_id, return_amount) == return_thread_quota_2m_syscall_result(u2, cpu_id, return_amount),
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

/// Moving 1G quota from the running process of a cpu of `a` back to its container leaves the view of `b`
/// unchanged.
pub proof fn return_quota_1g_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_quota_1g_step_pre(old_u, cpu_id, return_amount),
        return_quota_1g_step(old_u, new_u, cpu_id, return_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same 1G quota return, taken by a cpu of `b` in both states, give equal views of `b` afterwards.
pub proof fn return_quota_1g_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        return_quota_1g_step_pre(u1, cpu_id, return_amount), return_quota_1g_step(u1, n1, cpu_id, return_amount),
        return_quota_1g_step_pre(u2, cpu_id, return_amount), return_quota_1g_step(u2, n2, cpu_id, return_amount),
        step_choice(StepLabel::ReturnQuota1g { return_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::ReturnQuota1g { return_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ReturnQuota1g { return_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let c = v.containers[cpu.owning_ctn];
        let p = v.processes[cpu.current_prc->Some_0];
        DomainView {
            cpus: v.cpus.update(cpu_id as int, Some(CpuU { lock_state: LockStateU::Unlocked, op: cpu_op_after_step(cpu.state), ..cpu })),
            containers: v.containers.insert(cpu.owning_ctn, ContainerU { lock_state: LockStateU::Unlocked, write_owner: None, quota_1g: (c.quota_1g + return_amount) as usize, ..c }),
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_1g: (p.quota_1g - return_amount) as usize, ..p }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `return_quota_1g_step_lr` preserves isolation.
pub proof fn return_quota_1g_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_quota_1g_step_pre(old_u, cpu_id, return_amount),
        return_quota_1g_step(old_u, new_u, cpu_id, return_amount),
    ensures isolated(new_u, a, b),
{
    reveal(return_quota_1g_step_pre); reveal(kernel_u_process2container_quota_1g_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The 1G quota return result of a running cpu of `b` reads only the view of `b` in the state at entry `u1` and in `m1`,
/// the state its second section starts from, in which the cpu still runs the same process of the same container.
pub proof fn return_quota_1g_syscall_result_oc(u1: KernelU, m1: KernelU, u2: KernelU, m2: KernelU, cpu_id: CpuId, return_amount: usize, b: RwLockContainerPtr)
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
    ensures return_quota_1g_syscall_result(u1, m1, cpu_id, return_amount) == return_quota_1g_syscall_result(u2, m2, cpu_id, return_amount),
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

/// Moving 1G quota from the running thread of a cpu of `a` back to its process leaves the view of `b`
/// unchanged.
pub proof fn return_thread_quota_1g_step_lr(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_thread_quota_1g_step_pre(old_u, cpu_id, return_amount),
        return_thread_quota_1g_step(old_u, new_u, cpu_id, return_amount),
    ensures domain_view(new_u, b) =~~= domain_view(old_u, b),
{ reveal(kernel_u_thread2process_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); }

/// Equal views of `b` and the same thread 1G quota return, taken by a cpu of `b` in both states, give equal views of `b`
/// afterwards.
pub proof fn return_thread_quota_1g_steps_from_equal_views_implies_equal_views(u1: KernelU, n1: KernelU, u2: KernelU, n2: KernelU, cpu_id: CpuId,
    return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1), kernel_u_ownership_wf(u2),
        u1.ctn_mp.dom().contains(b), steps_in_domain(u1, cpu_id, b),
        domain_view(u1, b) =~~= domain_view(u2, b),
        return_thread_quota_1g_step_pre(u1, cpu_id, return_amount), return_thread_quota_1g_step(u1, n1, cpu_id, return_amount),
        return_thread_quota_1g_step_pre(u2, cpu_id, return_amount), return_thread_quota_1g_step(u2, n2, cpu_id, return_amount),
        step_choice(StepLabel::ReturnThreadQuota1g { return_amount }, u1, n1, cpu_id, b) == step_choice(StepLabel::ReturnThreadQuota1g { return_amount }, u2, n2, cpu_id, b),
        peer_objects_agree(StepLabel::ReturnThreadQuota1g { return_amount }, u1, u2, cpu_id),
    ensures domain_view(n1, b) =~~= domain_view(n2, b),
{
    let post = |v: DomainView| {
        let cpu = v.cpus[cpu_id as int]->Some_0;
        let p = v.processes[cpu.current_prc->Some_0];
        let t = v.threads[cpu.current_thrd->Some_0];
        DomainView {
            processes: v.processes.insert(cpu.current_prc->Some_0, ProcessU { quota_1g: (p.quota_1g + return_amount) as usize, ..p }),
            threads: v.threads.insert(cpu.current_thrd->Some_0, ThreadU { quota_1g: (t.quota_1g - return_amount) as usize, ..t }), ..v
        }
    };
    assert(domain_view(n1, b) =~~= post(domain_view(u1, b))) by { reveal(kernel_u_thread2process_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
    assert(domain_view(n2, b) =~~= post(domain_view(u2, b))) by { reveal(kernel_u_thread2process_quota_1g_moved); reveal(kernel_u_cpu_ownership_wf); };
}

/// The step of `return_thread_quota_1g_step_lr` preserves isolation.
pub proof fn return_thread_quota_1g_step_iso(old_u: KernelU, new_u: KernelU, cpu_id: CpuId, return_amount: usize, a: RwLockContainerPtr, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(old_u),
        isolated(old_u, a, b),
        steps_in_domain(old_u, cpu_id, a),
        return_thread_quota_1g_step_pre(old_u, cpu_id, return_amount),
        return_thread_quota_1g_step(old_u, new_u, cpu_id, return_amount),
    ensures isolated(new_u, a, b),
{
    reveal(kernel_u_thread2process_quota_1g_moved);
    process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, a); process_mappings_unchanged_implies_memory_view_unchanged(old_u, new_u, b);
    memory_view_unchanged_implies_memory_iso_preserved(old_u, new_u, a, b);
}

/// The thread 1G quota return result of a running cpu of `b` reads only the view of `b`.
pub proof fn return_thread_quota_1g_syscall_result_oc(u1: KernelU, u2: KernelU, cpu_id: CpuId, return_amount: usize, b: RwLockContainerPtr)
    requires
        kernel_u_ownership_wf(u1),
        steps_in_domain(u1, cpu_id, b),
        u1.cpu_arr[cpu_id as int].state is Running,
        domain_view(u1, b) =~~= domain_view(u2, b),
    ensures return_thread_quota_1g_syscall_result(u1, cpu_id, return_amount) == return_thread_quota_1g_syscall_result(u2, cpu_id, return_amount),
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
} // verus!
