use vstd::prelude::*;
use crate::*;
use super::syscall_mmap_4k_spec::*;

verus! {
/// The result `ret` read on `start_u`, the trace and empty-trace result the mmap attempt records, and, on success, every page
/// of the range mapped in the current process's table of `post`, give the syscall's postcondition from the entry projection `pre`.
pub(super) proof fn mmap_4k_syscall_ensures_from_k(pre: KernelU, post: &KernelK, trace: Seq<KernelStep>, start_u: KernelU,
    cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType)
    requires
        post.inv(),
        index_valid(NUM_CPUS, cpu_id),
        ret == mmap_4k_syscall_result(start_u, cpu_id, va, range),
        !(mmap_4k_syscall_result(pre, cpu_id, va, range) is Success) && !(mmap_4k_syscall_result(pre, cpu_id, va, range) is ErrorVaInUse) ==> start_u == pre,
        ret is Success ==> mmap_4k_syscall_trace(trace, cpu_id, va, range, Map4kPhase::Read) && start_u == trace[0].old_u
            || mmap_4k_syscall_trace(trace, cpu_id, va, range, Map4kPhase::Fill) && start_u == trace[1].old_u,
        ret is Success ==> mmap_4k_syscall_success_mapped(post, cpu_id, va, range),
        !(ret is Success) ==> trace.len() == 0 || mmap_4k_syscall_failure_trace(trace, cpu_id, va, range) && start_u == trace[1].old_u,
        trace.len() == 0 ==> ret == mmap_4k_syscall_result(pre, cpu_id, va, range),
    ensures mmap_4k_syscall_ensures(pre, post, trace, cpu_id, va, range, ret),
{
    if ret is Success {
        let process = post.cpu_arr.spec_index(cpu_id).view().view().view().current_prc->Some_0;
        process_cpu_wf_at(post.prc_mp, post.cpu_arr, cpu_id);
        kernel_cpu_projection_at(post, cpu_id);
        kernel_process_projection_at(post, process);
    }
}

/// The entry state's K facts on the running thread, its process, and its pagetable decide the mmap result `ret`. A range result
/// checked on `cur`, which has the entry pagetable's mappings, is exact: a range found in use under a read lock has every leaf it
/// covers present, since its 2M windows are held with their leaves present and every 1G leaf is present, and `found` names a 4K
/// leaf in its index interval or, if there is none, some page is covered by a 2M or 1G leaf. Without a checked table, a range
/// result is only known to be success or in use.
pub(super) proof fn mmap_4k_result_from_k(krnl: &KernelK, cpu_id: CpuId, va: VAddr, range: usize, ret: RetValueType, cur: Option<WholePageTable>,
    found: Option<(L4Index, L3Index, L2Index, L1Index)>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        !(range == 0 || range > usize::MAX / 4096 || !spec_va_4k_valid(va) || va >= usize::MAX - range * 4096 || !spec_va_4k_range_valid(va, range)),
        cur is Some && ret is ErrorVaInUse ==> spec_va_range_4k(va, range).wf(),
        {
            let cpu = krnl.cpu_arr.spec_index(cpu_id).value;
            let thrd_ptr = cpu.view().view().current_thrd->Some_0;
            let thread = krnl.thrd_mp.spec_index(thrd_ptr);
            let process = krnl.prc_mp.spec_index(thread.view().owning_prc);
            let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), process.view().pt_ptr);
            let va_range = spec_va_range_4k(va, range);
            let start = spec_va2index(va);
            let end = spec_va2index(va_range.view()[range - 1]);
            let checked = cur->Some_0;
            let clear = checked.spec_mapping_4k_range_empty(start, end) && forall|j: int| #![trigger va_range.view()[j]] 0 <= j < range ==> {
                let idx = spec_va2index(va_range.view()[j]);
                &&& !checked.mapping_1g().dom().contains(spec_index2va((idx.0, idx.1, 0, 0)))
                &&& !checked.mapping_2m().dom().contains(spec_index2va((idx.0, idx.1, idx.2, 0)))
                &&& !checked.mapping_4k().dom().contains(va_range.view()[j])
            };
            &&& ret is CpuIdle ==> !(cpu.view().view().state is Running) || cpu.being_killed()
            &&& !(ret is CpuIdle) ==> cpu.view().view().state is Running && !cpu.being_killed() && cpu.view().view().current_thrd is Some
            &&& !(ret is CpuIdle) ==> krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.prc_mp.dom().contains(thread.view().owning_prc)
            &&& ret is ErrorThreadKilled ==> thread.being_killed()
            &&& ret is ErrorNoQuota ==> !thread.being_killed() && thread.view().quota_4k < 4 * range
            &&& (ret is Success || ret is Error || ret is ErrorVaInUse) ==> !thread.being_killed() && thread.view().quota_4k >= 4 * range && krnl.pt_mp.dom().contains(process.view().pt_ptr)
            &&& (ret is Success || ret is ErrorVaInUse) ==> !process.view().zombie && spec_v2l4index(va) >= table.kernel_l4_end()
            &&& cur is Some && (ret is Success || ret is ErrorVaInUse) ==> {
                &&& checked.mapping_4k() == table.mapping_4k()
                &&& checked.mapping_2m() == table.mapping_2m()
                &&& checked.mapping_1g() == table.mapping_1g()
            }
            &&& cur is Some && ret is ErrorVaInUse ==> checked.leaves_present() || {
                &&& forall|w: WindowVa| #![trigger va_range_2m_windows(va_range).contains(w)] va_range_2m_windows(va_range).contains(w) ==> checked.window_leaves_present(w)
                &&& forall|v: VAddr| #![trigger checked.mapping_1g().dom().contains(v)] checked.mapping_1g().dom().contains(v) ==> checked.mapping_1g().spec_index(v).present
                &&& found is Some ==> {
                    let f = found->Some_0;
                    &&& pei_valid(f.0) && pei_valid(f.1) && pei_valid(f.2) && pei_valid(f.3)
                    &&& spec_l4_index_path_le(start, f)
                    &&& spec_l4_index_path_le(f, end)
                    &&& checked.mapping_4k().dom().contains(spec_index2va(f))
                }
                &&& found is None ==> checked.spec_mapping_4k_range_empty(start, end)
                &&& found is None ==> checked.spec_mapping_4k_va_range_empty(va, va_range.view()[range - 1])
            }
            &&& ret is Error ==> spec_v2l4index(va) < table.kernel_l4_end()
            &&& cur is Some && ret is Success ==> clear
            &&& cur is Some && ret is ErrorVaInUse ==> !clear
            &&& ret is CpuIdle || ret is ErrorThreadKilled || ret is ErrorNoQuota || ret is Error || ret is Success || ret is ErrorVaInUse
        },
    ensures
        cur is Some || !(ret is Success || ret is ErrorVaInUse) ==> mmap_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range) == ret,
        ret is Success || ret is ErrorVaInUse ==> mmap_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range) is Success
            || mmap_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, range) is ErrorVaInUse,
{
    let c = krnl.cpu_arr.spec_index(cpu_id).value.view().view();
    let thread = krnl.thrd_mp.spec_index(c.current_thrd->Some_0).view();
    kernel_cpu_projection_at(krnl, cpu_id);
    if !(ret is CpuIdle) {
        kernel_cpu_thread_projection_at(krnl, cpu_id, thread.owning_prc, c.current_thrd->Some_0, None);
        if ret is Success || ret is Error || ret is ErrorVaInUse { kernel_l4_end_projection_at(krnl, krnl.prc_mp.spec_index(thread.owning_prc).view().pt_ptr); }
        if ret is Success || ret is ErrorVaInUse { kernel_pagetable_mappings_projection_at(krnl, thread.owning_prc); kernel_process_projection_at(krnl, thread.owning_prc); }
        if cur is Some && ret is ErrorVaInUse {
            let checked = cur->Some_0;
            let va_range = spec_va_range_4k(va, range);
            let last = va_range.view()[range - 1];
            let (s4, s3, s2, s1) = spec_va2index(va);
            let (e4, e3, e2, e1) = spec_va2index(last);
            let u_table = kernel_k_to_kernel_u(*krnl).prc_mp[thread.owning_prc].pt->Some_0;
            assert(last == spec_va_add_range_4k(va, (range - 1) as usize) && spec_va_4k_valid(last)) by { va_range.wf_implies_view_index_is_start_plus_offset(); };
            assert(spec_index2va((s4, s3, s2, s1)) == va && spec_index2va((e4, e3, e2, e1)) == last && pei_valid(s4) && pei_valid(s3) && pei_valid(s2) && pei_valid(s1)
                && pei_valid(e4) && pei_valid(e3) && pei_valid(e2) && pei_valid(e1)) by { broadcast use spec_va_4k_valid_index_roundtrip; };
            assert forall|l4i: L4Index, l3i: L3Index, l2i: L2Index, l1i: L1Index|
                pei_valid(l4i) && pei_valid(l3i) && pei_valid(l2i) && pei_valid(l1i) && spec_l4_index_path_le((s4, s3, s2, s1), (l4i, l3i, l2i, l1i))
                && spec_l4_index_path_le((l4i, l3i, l2i, l1i), (e4, e3, e2, e1)) && #[trigger] u_table.mapping_4k.dom().contains(spec_index2va((l4i, l3i, l2i, l1i)))
                implies ({
                    let k = ((spec_index2va((l4i, l3i, l2i, l1i)) - va) / 4096) as int;
                    &&& 0 <= k < range
                    &&& va_range.view()[k] == spec_index2va((l4i, l3i, l2i, l1i))
                }) by {
                let x = spec_index2va((l4i, l3i, l2i, l1i));
                assert(spec_index2va((s4, s3, s2, s1)) <= spec_index2va((l4i, l3i, l2i, l1i)) && spec_index2va((l4i, l3i, l2i, l1i)) <= spec_index2va((e4, e3, e2, e1))
                    && (spec_index2va((l4i, l3i, l2i, l1i)) - spec_index2va((s4, s3, s2, s1))) % 4096 == 0) by (bit_vector)
                    requires
                        s4 < 512 && s3 < 512 && s2 < 512 && s1 < 512 && e4 < 512 && e3 < 512 && e2 < 512 && e1 < 512 && l4i < 512 && l3i < 512 && l2i < 512 && l1i < 512,
                        s4 < l4i || (s4 == l4i && (s3 < l3i || (s3 == l3i && (s2 < l2i || (s2 == l2i && s1 <= l1i))))),
                        l4i < e4 || (l4i == e4 && (l3i < e3 || (l3i == e3 && (l2i < e2 || (l2i == e2 && l1i <= e1))))),
                ;
                let k = (x - va) / 4096;
                assert(va_range.view()[k as int] == spec_va_add_range_4k(va, k as usize)) by { va_range.wf_implies_view_index_is_start_plus_offset(); };
            };
            if !checked.leaves_present() {
                if found is Some {
                    let f = found->Some_0;
                    let fv = spec_index2va((f.0, f.1, f.2, f.3));
                    va_range_2m_windows_contains_window_of_every_va_in_range(va_range);
                    spec_va_4k_index_roundtrip_at(va, spec_v2l4index(va), spec_v2l3index(va), spec_v2l2index(va), spec_v2l1index(va));
                    spec_va_4k_index_roundtrip_at(fv, f.0, f.1, f.2, f.3);
                    assert(u_table.mapping_4k.dom().contains(fv));
                } else { reveal(WholePageTable::spec_mapping_4k_va_range_empty); va_range_2m_windows_contains_window_of_first_n_pages(va_range, range as int); }
            }
        }
    }
}

/// The entry state's running thread's container is in the user view, as the enter step requires.
pub(super) proof fn mmap_4k_enter_step_pre_from_k(krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.ctn_mp.dom().contains(krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
    ensures
        kernel_k_to_kernel_u(*krnl).ctn_mp.dom().contains(kernel_k_to_kernel_u(*krnl).thrd_mp.spec_index(thrd_ptr).owning_ctn),
{ kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); }

/// Write-locking the caller's cpu and thread, which entering to fill already holds, with the cpu inside its kernel step, locking
/// its pagetable `pagetable_ptr` for `phase`, setting its range windows to `windows`, the window locks of `krnl` after locking
/// `range`, and recording the first page is the enter step from `krnl`'s projection to `post` when the syscall succeeds there.
pub(super) proof fn mmap_4k_enter_step_from_u(krnl: &KernelK, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable_ptr: RwLockPageTableRoot, va: VAddr, len: usize, range: VaRange4k, phase: Map4kPhase, windows: Map<WindowVa, LockStateU>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        range == spec_va_range_4k(va, len),
        range.wf(),
        mmap_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, len) is Success,
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        windows == pagetable_window_locks_after_locking_range(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range, cpu_id),
        pagetable_range_windows_unlocked(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range),
        phase is Read ==> pagetable_range_windows_exist(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range),
        {
            let pre = kernel_k_to_kernel_u(*krnl);
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let pagetable = process.pt->Some_0;
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.syscall_progress is None
            &&& thread.owning_prc == prc_ptr
            &&& pre.ctn_mp.dom().contains(thread.owning_ctn)
            &&& !(phase is Filled)
            &&& phase is Read ==> cpu.lock_state is Unlocked && thread.lock_state is Unlocked && !(pagetable.lock_state is WriteLocked)
            &&& phase is Fill ==> cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && pagetable.lock_state is Unlocked
            &&& post == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU {
                    lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::Mmap4k { range, mapped: 0, directory: Map4kDirectory::None, phase }), ..thread
                }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    pt: Some(PageTableU { lock_state: if phase is Read { pagetable.lock_state.with_reader(cpu_id) } else { LockStateU::WriteLocked { writer: cpu_id } }, pt_window_locks: windows, ..pagetable }),
                    ..process
                }),
                ..pre
            })
        },
    ensures
        mmap_4k_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, range, phase),
        mmap_4k_enter_step(kernel_k_to_kernel_u(*krnl), post, cpu_id, range, phase),
{
    kernel_cpu_projection_at(krnl, cpu_id); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr);
    reveal(mmap_4k_enter_step_pre); reveal(mmap_4k_enter_step);
}

/// Entering to fill in two sections, first locking the pagetable `pagetable_ptr` and recording the first page from `krnl`'s
/// projection to `mid`, then locking the range's existing windows from `mid` to `post` with the thread's quota and progress kept,
/// is the enter step from `krnl`'s projection to `post`.
pub(super) proof fn mmap_4k_fill_enter_step_from_u(krnl: &KernelK, mid: KernelU, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable_ptr: RwLockPageTableRoot, va: VAddr, len: usize, range: VaRange4k, windows: Map<WindowVa, LockStateU>, quota: usize, progress: Option<SyscallProgress>,
    owner: RwLockProcessPtr)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        range == spec_va_range_4k(va, len),
        range.wf(),
        mmap_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, len) is Success,
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        windows == pagetable_window_locks_after_locking_range(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range, cpu_id),
        pagetable_range_windows_unlocked(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range),
        owner == prc_ptr,
        {
            let pre = kernel_k_to_kernel_u(*krnl);
            let cpu = pre.cpu_arr[cpu_id as int];
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            &&& cpu.current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.syscall_progress is None
            &&& thread.owning_prc == prc_ptr
            &&& pre.ctn_mp.dom().contains(thread.owning_ctn)
            &&& cpu.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && thread.lock_state == (LockStateU::WriteLocked { writer: cpu_id }) && process.pt->Some_0.lock_state is Unlocked
            &&& mid == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..cpu }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU {
                    lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: Some(SyscallProgress::Mmap4k { range, mapped: 0, directory: Map4kDirectory::None, phase: Map4kPhase::Fill }),
                    ..thread
                }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..process.pt->Some_0 }), ..process }),
                ..pre
            })
        },
        mid.thrd_mp.spec_index(thrd_ptr).quota_4k == quota,
        mid.thrd_mp.spec_index(thrd_ptr).syscall_progress == progress,
        post == (KernelU {
            thrd_mp: mid.thrd_mp.insert(thrd_ptr, ThreadU { quota_4k: quota, syscall_progress: progress, ..mid.thrd_mp.spec_index(thrd_ptr) }),
            prc_mp: if mid.prc_mp.dom().contains(owner) && mid.prc_mp[owner].pt is Some {
                mid.prc_mp.insert(owner, ProcessU { pt: Some(PageTableU { pt_window_locks: windows, ..mid.prc_mp[owner].pt->Some_0 }), ..mid.prc_mp[owner] })
            } else { mid.prc_mp },
            ..mid
        }),
    ensures
        mmap_4k_enter_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, range, Map4kPhase::Fill),
        mmap_4k_enter_step(kernel_k_to_kernel_u(*krnl), post, cpu_id, range, Map4kPhase::Fill),
{
    let pre = kernel_k_to_kernel_u(*krnl);
    let process = pre.prc_mp.spec_index(prc_ptr);
    kernel_process_projection_at(krnl, prc_ptr);
    assert(post.thrd_mp =~= mid.thrd_mp);
    assert(post.prc_mp =~= pre.prc_mp.insert(prc_ptr, ProcessU {
        pt: Some(PageTableU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, pt_window_locks: windows, ..process.pt->Some_0 }), ..process
    }));
    mmap_4k_enter_step_from_u(krnl, post, cpu_id, prc_ptr, thrd_ptr, pagetable_ptr, va, len, range, Map4kPhase::Fill, windows);
}

/// The entry state's K facts on the running cpu and its current thread, both unlocked, with the syscall result success or in
/// use there, give the hold step's precondition.
pub(super) proof fn mmap_4k_hold_step_pre_from_k(krnl: &KernelK, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, va: VAddr, len: usize)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        spec_va_range_4k(va, len).wf(),
        len > 0,
        mmap_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, len) is Success || mmap_4k_syscall_result(kernel_k_to_kernel_u(*krnl), cpu_id, va, len) is ErrorVaInUse,
        !krnl.cpu_arr.spec_index(cpu_id).view().locked(),
        krnl.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        !krnl.thrd_mp.spec_index(thrd_ptr).locked(),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.ctn_mp.dom().contains(krnl.thrd_mp.spec_index(thrd_ptr).view().owning_ctn),
    ensures mmap_4k_hold_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id, spec_va_range_4k(va, len)),
{
    kernel_cpu_thread_projection_at(krnl, cpu_id, prc_ptr, thrd_ptr, None); kernel_process_projection_at(krnl, prc_ptr); thread_cpu_wf_cpu_at(krnl.thrd_mp, krnl.cpu_arr, cpu_id);
    reveal(mmap_4k_hold_step_pre);
}

/// Write-locking the caller's cpu and its current thread `thrd_ptr` with the cpu inside its kernel step and changing nothing
/// else is the hold step on `pre`/`post`.
pub(super) proof fn mmap_hold_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr),
        post == (KernelU {
            cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..pre.cpu_arr[cpu_id as int] }),
            thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..pre.thrd_mp.spec_index(thrd_ptr) }),
            ..pre
        }),
    ensures mmap_hold_step(pre, post, cpu_id),
{ reveal(mmap_hold_step); }

/// Unlocking the caller's cpu and its current thread `thrd_ptr`, both write-held by this cpu in `krnl`, with no progress recorded,
/// returning the cpu to its trap path, and changing nothing else is the release step from `krnl`'s projection to `post`.
pub(super) proof fn mmap_release_step_from_u(krnl: &KernelK, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.cpu_arr.spec_index(cpu_id).view().wlocked_by_thread(cpu_id),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).wlocked_by_thread(cpu_id),
        {
            let pre = kernel_k_to_kernel_u(*krnl);
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.spec_index(thrd_ptr).syscall_progress is None
            &&& post == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..pre.cpu_arr[cpu_id as int] }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre.thrd_mp.spec_index(thrd_ptr) }),
                ..pre
            })
        },
    ensures
        mmap_release_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        mmap_release_step(kernel_k_to_kernel_u(*krnl), post, cpu_id),
{ kernel_cpu_projection_at(krnl, cpu_id); kernel_thread_projection_at(krnl, thrd_ptr); reveal(mmap_release_step_pre); reveal(mmap_release_step); }

/// Turning the fill phase's write lock on the pagetable `pagetable_ptr` into a read lock with its window locks kept as `windows` is
/// the downgrade step from `krnl`'s projection to `post`.
pub(super) proof fn mmap_4k_downgrade_step_from_u(krnl: &KernelK, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable_ptr: RwLockPageTableRoot, windows: Map<WindowVa, LockStateU>)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        windows == whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks,
        {
            let pre = kernel_k_to_kernel_u(*krnl);
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let progress = thread.syscall_progress->Some_0;
            let filled = SyscallProgress::Mmap4k { range: progress->Mmap4k_range, mapped: progress->Mmap4k_mapped, directory: Map4kDirectory::None, phase: Map4kPhase::Filled };
            &&& pre.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is WriteLocked
            &&& thread.owning_prc == prc_ptr
            &&& process.pt->Some_0.lock_state is WriteLocked
            &&& thread.syscall_progress is Some
            &&& progress is Mmap4k
            &&& progress->Mmap4k_phase is Fill
            &&& progress->Mmap4k_range.wf() && progress->Mmap4k_range.len > 0
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).kernel_l4_end() <= spec_v2l4index(progress->Mmap4k_range.start)
            &&& whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).higher.spec_mapping_4k_va_range_windows_exist(&progress->Mmap4k_range)
            &&& post == (KernelU {
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { syscall_progress: Some(filled), ..thread }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    pt: Some(PageTableU { lock_state: process.pt->Some_0.lock_state.with_reader(cpu_id), pt_window_locks: windows, ..process.pt->Some_0 }), ..process
                }),
                ..pre
            })
        },
    ensures
        mmap_4k_downgrade_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        mmap_4k_downgrade_step(kernel_k_to_kernel_u(*krnl), post, cpu_id),
{
    let progress = kernel_k_to_kernel_u(*krnl).thrd_mp.spec_index(thrd_ptr).syscall_progress->Some_0;
    kernel_process_projection_at(krnl, prc_ptr); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr);
    whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).range_windows_linked_implies_pagetable_range_windows_exist(progress->Mmap4k_range);
    reveal(mmap_4k_downgrade_step_pre); reveal(mmap_4k_downgrade_step);
}

/// Publishing the next recorded page under the mmap locks is the leaf step from `krnl`'s projection to `post`. The published
/// page is `Owned4k` in `krnl`, so no IOMMU table of `krnl` maps it and no 2M or 1G frame of `krnl` contains it.
pub(super) proof fn mmap_4k_leaf_step_from_u(krnl: &KernelK, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr, va: VAddr)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        {
            let pre = kernel_k_to_kernel_u(*krnl);
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let progress = thread.syscall_progress->Some_0;
            let entry = post.prc_mp.spec_index(prc_ptr).pt->Some_0.mapping_4k.spec_index(va);
            &&& pre.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is WriteLocked
            &&& thread.owning_prc == prc_ptr
            &&& pre.prc_mp.dom().contains(prc_ptr)
            &&& process.pt is Some
            &&& !(process.pt->Some_0.lock_state is Unlocked)
            &&& thread.syscall_progress is Some
            &&& progress is Mmap4k
            &&& !(progress->Mmap4k_phase is Fill)
            &&& progress->Mmap4k_mapped < progress->Mmap4k_range.len
            &&& progress->Mmap4k_range.view()[progress->Mmap4k_mapped as int] == va
            &&& thread.quota_4k >= 1
            &&& !process.pt->Some_0.mapping_4k.dom().contains(va)
            &&& entry.present
            &&& entry.write
            &&& !entry.execute_disable
            &&& entry.owning_ctn.view() == thread.owning_ctn
            &&& forall|p: RwLockProcessPtr, v: VAddr| #![trigger pre.prc_mp[p].pt->Some_0.mapping_4k[v]]
                pre.prc_mp.dom().contains(p) && pre.prc_mp[p].pt is Some && pre.prc_mp[p].pt->Some_0.mapping_4k.dom().contains(v)
                ==> pre.prc_mp[p].pt->Some_0.mapping_4k[v].addr != entry.addr
            &&& page_ptr_valid(entry.addr)
            &&& krnl.pg_arr.spec_index(page_ptr2page_index(entry.addr)).view().view().state is Owned4k
            &&& post == (KernelU {
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { quota_4k: (thread.quota_4k - 1) as usize, syscall_progress: mmap_4k_progress_after_leaf(thread.syscall_progress), ..thread }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU { pt: Some(PageTableU { mapping_4k: process.pt->Some_0.mapping_4k.insert(va, entry), ..process.pt->Some_0 }), ..process }),
                ..pre
            })
        },
    ensures
        mmap_4k_leaf_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        mmap_4k_leaf_step(kernel_k_to_kernel_u(*krnl), post, cpu_id),
{
    let addr = post.prc_mp.spec_index(prc_ptr).pt->Some_0.mapping_4k.spec_index(va).addr;
    kernel_owned_4k_page_implies_u_outside_iommu_4k_mappings(*krnl, addr);
    kernel_owned_4k_page_implies_u_outside_2m_mapping_frames(*krnl, addr); kernel_owned_4k_page_implies_u_outside_1g_mapping_frames(*krnl, addr);
    kernel_owned_page_implies_u_no_usable_translation_overlaps_frame(*krnl, PageSize::SZ4k, addr);
    reveal(mmap_4k_leaf_step_pre); reveal(mmap_4k_leaf_step);
}

/// A leaf step recorded from `pre` to `post` after middle steps that start at `start`, where `post` publishes the present, writable,
/// executable leaf `va`, page `mapped` of the recorded range, from an `Owned4k` page under the pagetable's read lock and charges the
/// thread one 4K quota, leaves only middle steps.
pub(super) proof fn mmap_4k_leaf_step_from_k(
    steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: &KernelK, post: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr,
    prc_ptr: RwLockProcessPtr, pagetable_ptr: RwLockPageTableRoot, va: VAddr, range: VaRange4k, mapped: usize, phase: Map4kPhase,
)
    requires
        lctx.cpu_id() == cpu_id, 0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> mmap_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(KernelStep { old_u: kernel_k_to_kernel_u(*pre), new_u: kernel_k_to_kernel_u(*post) }),
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        typed_lock_maps_aligned(post, lctx),
        pre.thrd_mp.typed_lock_map_aligned(lctx.thread_lock_map(), lctx.thread_id()),
        pre.pt_mp.typed_lock_map_aligned(lctx.pagetable_lock_map(), lctx.thread_id()),
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), pagetable_ptr, TypedLockMode::Read),
        *post == (KernelK { pt_mp: post.pt_mp, pt_lower: post.pt_lower, pg_arr: post.pg_arr, thrd_mp: post.thrd_mp, ..*pre }),
        post.thrd_mp.unchanged_except(&pre.thrd_mp, thrd_ptr),
        post.thrd_mp.spec_index(thrd_ptr).view() == (Thread {
            quota_4k: post.thrd_mp.spec_index(thrd_ptr).view().quota_4k, temp_allc_cache_4k: post.thrd_mp.spec_index(thrd_ptr).view().temp_allc_cache_4k,
            syscall_progress: post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress, ..pre.thrd_mp.spec_index(thrd_ptr).view()
        }),
        post.thrd_mp.spec_index(thrd_ptr).being_killed() == pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_prc == Some(prc_ptr),
        pre.prc_mp.spec_index(prc_ptr).view_rodata().view().pt_ptr == pagetable_ptr,
        post.pt_mp.unchanged_except(&pre.pt_mp, pagetable_ptr),
        post.pt_mp.spec_index(pagetable_ptr).locking_thread() == pre.pt_mp.spec_index(pagetable_ptr).locking_thread(),
        post.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts() == pre.pt_mp.spec_index(pagetable_ptr).view().higher.pci.mapping_counts(),
        post.pt_lower.view() == pre.pt_lower.view().insert(pagetable_ptr, post.pt_lower.view().spec_index(pagetable_ptr)),
        !whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k().dom().contains(va),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_4k().insert(va, whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(va)),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(va).present,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_2m(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).mapping_1g(),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).lower.pt_window_locks == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), pagetable_ptr).lower.pt_window_locks,
        page_ptr_valid(whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(va).addr),
        pre.pg_arr.spec_index(page_ptr2page_index(whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(va).addr)).view().view().state is Owned4k,
        pre.cpu_arr.spec_index(cpu_id).view().view().view().current_thrd == Some(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_prc == prc_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k >= 1,
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Mmap4k { range: r, mapped: m, phase: p, .. }) && r == range && m == mapped && p == phase,
        !(phase is Fill),
        mapped < range.len,
        range.view()[mapped as int] == va,
        post.thrd_mp.spec_index(thrd_ptr).view().quota_4k == pre.thrd_mp.spec_index(thrd_ptr).view().quota_4k - 1,
        post.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == mmap_4k_progress_after_leaf(pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()),
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(va).write,
        !whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(va).execute_disable,
        whole_pagetable(post.pt_mp, post.pt_lower.view(), pagetable_ptr).mapping_4k().spec_index(va).owning_ctn.view() == pre.thrd_mp.spec_index(thrd_ptr).view().owning_ctn,
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> mmap_4k_middle_step(steps.view()[j], cpu_id),
{
    kernel_thread_quota_4k_progress_and_4k_mapping_added_pagetable_rlocked_implies_u_step(pre, post, lctx, cpu_id, thrd_ptr, prc_ptr, pagetable_ptr, va);
    mmap_4k_leaf_step_from_u(pre, kernel_k_to_kernel_u(*post), cpu_id, prc_ptr, thrd_ptr, va);
    mmap_4k_middle_steps_from_leaf(steps, before, start, cpu_id);
}

/// Clearing the progress and releasing the mmap locks after the whole recorded range `range` is mapped, setting the window locks
/// of pagetable `pagetable_ptr` to `windows`, those of `krnl` after unlocking `range`, returning the cpu to its trap path, and
/// dropping the cpu's read hold on the pagetable, is the exit step from `krnl`'s projection to `post`.
pub(super) proof fn mmap_4k_exit_step_from_u(krnl: &KernelK, post: KernelU, cpu_id: CpuId, prc_ptr: RwLockProcessPtr, thrd_ptr: RwLockThreadPtr,
    pagetable_ptr: RwLockPageTableRoot, range: VaRange4k, windows: Map<WindowVa, LockStateU>)
    requires
        index_valid(NUM_CPUS, cpu_id),
        krnl.prc_mp.dom().contains(prc_ptr),
        !krnl.prc_mp.spec_index(prc_ptr).view().zombie,
        krnl.prc_mp.spec_index(prc_ptr).view().pt_ptr == pagetable_ptr,
        krnl.pt_mp.dom().contains(pagetable_ptr),
        krnl.pt_mp.spec_index(pagetable_ptr).rlocked_by_thread(cpu_id),
        windows == pagetable_window_locks_after_unlocking_range(whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), pagetable_ptr).lower.pt_window_locks, range),
        {
            let pre = kernel_k_to_kernel_u(*krnl);
            let thread = pre.thrd_mp.spec_index(thrd_ptr);
            let process = pre.prc_mp.spec_index(prc_ptr);
            let progress = thread.syscall_progress->Some_0;
            &&& pre.cpu_arr[cpu_id as int].lock_state == (LockStateU::WriteLocked { writer: cpu_id })
            &&& pre.cpu_arr[cpu_id as int].current_thrd == Some(thrd_ptr)
            &&& pre.thrd_mp.dom().contains(thrd_ptr)
            &&& thread.lock_state is WriteLocked
            &&& thread.owning_prc == prc_ptr
            &&& thread.syscall_progress is Some
            &&& progress is Mmap4k
            &&& !(progress->Mmap4k_phase is Fill)
            &&& progress->Mmap4k_range == range
            &&& progress->Mmap4k_mapped == range.len
            &&& progress->Mmap4k_directory is None
            &&& post == (KernelU {
                cpu_arr: pre.cpu_arr.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op: CpuOpState::Trap, ..pre.cpu_arr[cpu_id as int] }),
                thrd_mp: pre.thrd_mp.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..thread }),
                prc_mp: pre.prc_mp.insert(prc_ptr, ProcessU {
                    pt: Some(PageTableU { lock_state: process.pt->Some_0.lock_state.without_reader(cpu_id), pt_window_locks: windows, ..process.pt->Some_0 }), ..process
                }),
                ..pre
            })
        },
    ensures
        mmap_4k_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        mmap_4k_exit_step(kernel_k_to_kernel_u(*krnl), post, cpu_id),
{ kernel_process_projection_at(krnl, prc_ptr); reveal(mmap_4k_exit_step_pre); reveal(mmap_4k_exit_step); }

/// Directory steps appended after middle steps that start at `start` are middle steps.
pub(super) proof fn mmap_4k_middle_steps_from_directory(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> mmap_4k_middle_step(before[j], cpu_id),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> {
            &&& mmap_4k_directory_step_pre(steps.view()[j].old_u, cpu_id)
            &&& mmap_4k_directory_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id)
        },
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> mmap_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(mmap_4k_middle_step); }

/// A leaf step pushed after middle steps that start at `start` is a middle step.
pub(super) proof fn mmap_4k_middle_steps_from_leaf(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> mmap_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(steps.view().last()),
        mmap_4k_leaf_step_pre(steps.view().last().old_u, cpu_id),
        mmap_4k_leaf_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> mmap_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(mmap_4k_middle_step); }

/// A downgrade step pushed after middle steps that start at `start` is a middle step.
pub(super) proof fn mmap_4k_middle_steps_from_downgrade(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len() ==> mmap_4k_middle_step(before[j], cpu_id),
        steps.view() == before.push(steps.view().last()),
        mmap_4k_downgrade_step_pre(steps.view().last().old_u, cpu_id),
        mmap_4k_downgrade_step(steps.view().last().old_u, steps.view().last().new_u, cpu_id),
    ensures
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> mmap_4k_middle_step(steps.view()[j], cpu_id),
{ reveal(mmap_4k_middle_step); }

/// The hold step recorded on an empty trace is the partial trace after holding.
pub(super) proof fn mmap_4k_trace_hold_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, range: VaRange4k)
    requires
        before.len() == 0,
        steps.view() == record_u_change(before, pre, post),
        mmap_4k_hold_step_pre(pre, cpu_id, range),
        mmap_hold_step(pre, post, cpu_id),
    ensures
        mmap_4k_trace_after_hold(steps.view(), cpu_id, range),
        steps.view().len() == 1,
{ reveal(mmap_4k_hold_step_pre); reveal(mmap_hold_step); reveal(mmap_4k_trace_after_hold); }

/// The release step recorded after the partial trace after holding is the failure trace.
pub(super) proof fn mmap_4k_trace_release_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize)
    requires
        mmap_4k_trace_after_hold(before, cpu_id, spec_va_range_4k(va, range)),
        steps.view() == record_u_change(before, pre, post),
        mmap_release_step_pre(pre, cpu_id),
        mmap_release_step(pre, post, cpu_id),
    ensures
        mmap_4k_syscall_failure_trace(steps.view(), cpu_id, va, range),
        steps.view().len() == 2,
        steps.view()[1].old_u == pre,
{ reveal(mmap_release_step_pre); reveal(mmap_release_step); reveal(mmap_4k_trace_after_hold); reveal(mmap_4k_syscall_failure_trace); }

/// The enter step pushed onto an empty trace to read, or onto the partial trace after holding to fill, is the partial trace
/// after entering.
pub(super) proof fn mmap_4k_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, range: VaRange4k, phase: Map4kPhase)
    requires
        phase is Read || phase is Fill,
        phase is Read ==> before.len() == 0,
        phase is Fill ==> mmap_4k_trace_after_hold(before, cpu_id, range),
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        mmap_4k_enter_step_pre(pre, cpu_id, range, phase),
        mmap_4k_enter_step(pre, post, cpu_id, range, phase),
    ensures
        mmap_4k_trace_after_enter(steps.view(), cpu_id, range, phase),
{ reveal(mmap_4k_trace_after_hold); reveal(mmap_4k_trace_after_enter); }

/// The middle steps appended after the enter step give the partial trace after mapping the range.
pub(super) proof fn mmap_4k_trace_middle_steps(steps: &KernelSteps, before: Seq<KernelStep>, cpu_id: CpuId, range: VaRange4k, phase: Map4kPhase)
    requires
        mmap_4k_trace_after_enter(before, cpu_id, range, phase),
        before.len() + range.len <= steps.view().len() <= before.len() + 4 * range.len + 1,
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> mmap_4k_middle_step(steps.view()[j], cpu_id),
    ensures
        mmap_4k_trace_after_middle(steps.view(), cpu_id, range, phase),
{ reveal(mmap_4k_trace_after_enter); reveal(mmap_4k_trace_after_middle); }

/// The exit step pushed after the mapped partial trace completes the syscall trace.
pub(super) proof fn mmap_4k_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, va: VAddr, range: usize, phase: Map4kPhase)
    requires
        mmap_4k_trace_after_middle(before, cpu_id, spec_va_range_4k(va, range), phase),
        phase is Read || phase is Fill,
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        mmap_4k_exit_step_pre(pre, cpu_id),
        mmap_4k_exit_step(pre, post, cpu_id),
    ensures
        mmap_4k_syscall_trace(steps.view(), cpu_id, va, range, phase),
{ reveal(mmap_4k_trace_after_middle); reveal(mmap_4k_syscall_trace); }
} // verus!
