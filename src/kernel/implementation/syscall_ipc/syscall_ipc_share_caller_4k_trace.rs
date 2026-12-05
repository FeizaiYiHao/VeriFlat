use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::{assert_maps_equal, assert_maps_equal_internal, assert_seqs_equal, assert_seqs_equal_internal};
use crate::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_share_caller_4k_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_spec::*;
#[cfg(verus_keep_ghost)]
use super::syscall_ipc_page_fault_trace::page_fault_caller_entry_result_from_k;

verus! {
/// Share and downgrade steps appended after caller-share range steps that start at `start` are caller-share range steps.
pub(super) proof fn share_caller_4k_range_steps_from_share(steps: &KernelSteps, before: Seq<KernelStep>, start: int, cpu_id: CpuId)
    requires
        0 <= start <= before.len() <= steps.view().len(),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] before.len() <= j < steps.view().len() ==> share_4k_range_step(steps.view()[j], cpu_id)
            || share_caller_4k_downgrade_step_pre(steps.view()[j].old_u, cpu_id) && share_caller_4k_downgrade_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id),
    ensures (forall|j: int| #![trigger before[j]] start <= j < before.len() ==> share_caller_4k_range_step(before[j], cpu_id))
        ==> forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len() ==> share_caller_4k_range_step(steps.view()[j], cpu_id),
{
    if forall|j: int| #![trigger before[j]] start <= j < before.len() ==> share_caller_4k_range_step(before[j], cpu_id) { reveal(share_caller_4k_range_step); }
}

/// The hold step recorded on an empty trace is the partial trace after holding.
pub(super) proof fn share_caller_4k_trace_hold_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K)
    requires
        before.len() == 0,
        steps.view() == record_user_view_change(before, pre, post),
        share_caller_4k_hold_step_pre(pre, cpu_id, source, target),
        share_caller_4k_hold_step(pre, post, cpu_id),
    ensures
        share_caller_4k_trace_after_hold(steps.view(), cpu_id, source, target),
        steps.view().len() == 1,
{ reveal(share_caller_4k_hold_step_pre); reveal(share_caller_4k_hold_step); reveal(share_caller_4k_trace_after_hold); }

/// The release step recorded after the partial trace after holding, when the fill-phase result of its state is a rejection, is the
/// failure trace.
pub(super) proof fn share_caller_4k_trace_release_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source_va: VAddr,
    target_va: VAddr, range: usize)
    requires
        steps.view() == record_user_view_change(before, pre, post),
        !(share_caller_4k_syscall_result(pre, cpu_id, source_va, target_va, range, Mmap4kPhase::Fill) is Success),
        share_caller_4k_release_step_pre(pre, cpu_id),
        share_caller_4k_release_step(pre, post, cpu_id),
    ensures
        steps.view().len() == before.len() + 1,
        share_caller_4k_trace_after_hold(before, cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range))
            ==> share_caller_4k_syscall_failure_trace(steps.view(), cpu_id, source_va, target_va, range) && steps.view()[1].old_u == pre && steps.view().len() == 2,
{
    assert(steps.view().len() == before.len() + 1) by { reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step); };
    if share_caller_4k_trace_after_hold(before, cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range)) {
        reveal(share_caller_4k_trace_after_hold); reveal(share_caller_4k_syscall_failure_trace);
    }
}

/// The enter step pushed onto an empty trace to read, or onto the partial trace after holding to fill, is the partial trace after
/// entering.
pub(super) proof fn share_caller_4k_trace_enter_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source: VaRange4K, target: VaRange4K,
    phase: Mmap4kPhase)
    requires
        phase is Read || phase is Fill,
        phase is Read ==> before.len() == 0,
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        share_caller_4k_enter_step_pre(pre, cpu_id, source, target, phase),
        share_caller_4k_enter_step(pre, post, cpu_id, source, target, phase),
    ensures phase is Read || share_caller_4k_trace_after_hold(before, cpu_id, source, target)
        ==> share_caller_4k_trace_after_enter(steps.view(), cpu_id, source, target, phase),
{
    if phase is Read || share_caller_4k_trace_after_hold(before, cpu_id, source, target) {
        reveal(share_caller_4k_trace_after_hold); reveal(share_caller_4k_trace_after_enter);
    }
}

/// The range steps appended after the enter step give the partial trace after sharing every page: when the fill loop ran, the caller
/// had three 4K quota per page at the fill attempt's start; when it was skipped, the first step after entering is the downgrade, which
/// installs no page-table page.
pub(super) proof fn share_caller_4k_trace_range_steps(steps: &KernelSteps, entered: Seq<KernelStep>, cpu_id: CpuId, source: VaRange4K, target: VaRange4K, phase: Mmap4kPhase,
    filled: bool, entered_k: KernelK, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr)
    requires
        entered.len() + target.len <= steps.view().len(),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < entered.len() ==> steps.view()[j] == entered[j],
        phase is Fill && filled ==> index_valid(NUM_CPUS, cpu_id) && entered_k.cpu_arr.spec_index(cpu_id).view().view().view().current_thread == Some(thrd_ptr)
            && entered_k.thrd_mp.dom().contains(thrd_ptr) && entered_k.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr) && entered_k.thrd_mp.dom().contains(caller_ptr)
            && entered_k.thrd_mp.spec_index(caller_ptr).view().quota_4k >= 3 * target.len,
    ensures ({
        &&& share_caller_4k_trace_after_enter(entered, cpu_id, source, target, phase)
        &&& forall|j: int| #![trigger steps.view()[j]] entered.len() <= j < steps.view().len() ==> share_caller_4k_range_step(steps.view()[j], cpu_id)
        &&& phase is Fill ==> entered.last().old_u == kernel_k_to_kernel_u(entered_k)
        &&& phase is Fill && !filled ==> share_caller_4k_downgrade_step_pre(steps.view()[entered.len() as int].old_u, cpu_id)
            && share_caller_4k_downgrade_step(steps.view()[entered.len() as int].old_u, steps.view()[entered.len() as int].new_u, cpu_id)
    }) ==> share_caller_4k_trace_after_range(steps.view(), cpu_id, source, target, phase),
{
    if {
        &&& share_caller_4k_trace_after_enter(entered, cpu_id, source, target, phase)
        &&& forall|j: int| #![trigger steps.view()[j]] entered.len() <= j < steps.view().len() ==> share_caller_4k_range_step(steps.view()[j], cpu_id)
        &&& phase is Fill ==> entered.last().old_u == kernel_k_to_kernel_u(entered_k)
        &&& phase is Fill && !filled ==> share_caller_4k_downgrade_step_pre(steps.view()[entered.len() as int].old_u, cpu_id)
            && share_caller_4k_downgrade_step(steps.view()[entered.len() as int].old_u, steps.view()[entered.len() as int].new_u, cpu_id)
    } {
        reveal(share_caller_4k_trace_after_enter); reveal(share_caller_4k_trace_after_range);
        if phase is Fill && filled { kernel_cpu_projection_at(&entered_k, cpu_id); kernel_thread_projection_at(&entered_k, thrd_ptr); kernel_thread_projection_at(&entered_k, caller_ptr); }
        if phase is Fill && !filled {
            let step = steps.view()[entered.len() as int];
            assert(!share_4k_range_step(step, cpu_id)) by {
                reveal(share_4k_range_step); reveal(share_4k_directory_step); reveal(share_4k_leaf_step); reveal(share_caller_4k_downgrade_step); reveal(share_4k_directory_step_pre);
                reveal(share_4k_directory_pre_at); reveal(share_4k_leaf_step_pre); reveal(share_4k_leaf_pre_at); reveal(share_4k_directory_at); reveal(share_4k_leaf_at);
            };
        }
    }
}

/// The exit step pushed after the partial trace after sharing every page completes the syscall trace.
pub(super) proof fn share_caller_4k_trace_exit_step(steps: &KernelSteps, before: Seq<KernelStep>, pre: KernelU, post: KernelU, cpu_id: CpuId, source_va: VAddr, target_va: VAddr,
    range: usize, phase: Mmap4kPhase)
    requires
        phase is Read || phase is Fill,
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        share_caller_4k_exit_step_pre(pre, cpu_id),
        share_caller_4k_exit_step(pre, post, cpu_id),
    ensures
        share_caller_4k_trace_after_range(before, cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range), phase)
            ==> share_caller_4k_syscall_trace(steps.view(), cpu_id, source_va, target_va, range, phase) && steps.view().len() >= 2,
{
    if share_caller_4k_trace_after_range(before, cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range), phase) {
        reveal(share_caller_4k_trace_after_range); reveal(share_caller_4k_syscall_trace);
    }
}

/// The complete locked check result proves the same user table result at the entry attempt.
pub(super) proof fn share_caller_4k_checked_tables_result_from_k(
    krnl: &KernelK, lctx: &LocalContext, ctn_ptr: RwLockContainerPtr, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    source_process: RwLockProcessPtr, target_process: RwLockProcessPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot,
    source_range: VaRange4K, target_range: VaRange4K, ret: RetValueType, found: Option<(L4Index, L3Index, L2Index, L1Index)>,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        krnl.prc_mp.dom().contains(source_process),
        krnl.prc_mp.dom().contains(target_process),
        !krnl.prc_mp.spec_index(source_process).view().zombie,
        !krnl.prc_mp.spec_index(target_process).view().zombie,
        krnl.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        krnl.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        krnl.pt_mp.dom().contains(source_pagetable),
        krnl.pt_mp.dom().contains(target_pagetable),
        source_range.wf(),
        target_range.wf(),
        target_range.len > 0,
        ({
            let source_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable);
            let target_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
            &&& if spec_va2index(source_range.start).0 < source_table.kernel_l4_end() || spec_va2index(target_range.start).0 < target_table.kernel_l4_end() {
                ret == RetValueType::ErrorIpcRangeNotUser
            } else { share_caller_4k_check_result_k(krnl, lctx, &source_range, &target_range, source_pagetable, target_pagetable, ctn_ptr, ret, found) }
            &&& ret is ErrorVaInUse ==> target_table.leaves_present() || {
                &&& !(krnl.pt_mp.spec_index(target_pagetable).locking_thread() is Write)
                &&& forall|w: WindowVa| #![trigger va_range_2m_windows(target_range).contains(w)]
                    va_range_2m_windows(target_range).contains(w) && target_table.higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_table.window_leaves_present(w)
            }
        }),
    ensures share_caller_4k_tables_result(kernel_k_to_kernel_u(*krnl), cpu_id, source_range, target_range) == ret,
{
    reveal(share_caller_4k_check_result_k);
    share_caller_4k_tables_result_from_k(krnl, cpu_id, thrd_ptr, caller_ptr, source_process, target_process, source_pagetable, target_pagetable, source_range, target_range,
        ret, found);
}

/// The checks of a caller share on `krnl`, in the implementation's order on the running thread's page table and that of its recorded
/// caller, give `ret` as the table checks on its user projection. A target leaf the free check meets is visible: the target page table
/// has every leaf present, or it is not write-locked and every existing 2M window of the target range has its leaves present.
pub(super) proof fn share_caller_4k_tables_result_from_k(
    krnl: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, source_process: RwLockProcessPtr, target_process: RwLockProcessPtr,
    source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, source_range: VaRange4K, target_range: VaRange4K, ret: RetValueType,
    found: Option<(L4Index, L3Index, L2Index, L1Index)>,
)
    requires
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        krnl.prc_mp.dom().contains(source_process),
        krnl.prc_mp.dom().contains(target_process),
        !krnl.prc_mp.spec_index(source_process).view().zombie,
        !krnl.prc_mp.spec_index(target_process).view().zombie,
        krnl.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        krnl.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        krnl.pt_mp.dom().contains(source_pagetable),
        krnl.pt_mp.dom().contains(target_pagetable),
        source_range.wf(),
        target_range.wf(),
        target_range.len > 0,
        ({
            let source_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable);
            let target_table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
            let target_start = spec_va2index(target_range.start);
            let target_end = spec_va2index(target_range.view().spec_index(target_range.len - 1));
            let target_clear = target_table.spec_mapping_4k_range_empty(target_start, target_end) && forall|j: int| #![trigger target_range.view().spec_index(j)] 0 <= j < target_range.len ==> {
                let indices = spec_va2index(target_range.view().spec_index(j));
                &&& !target_table.mapping_1g().dom().contains(spec_index2va((indices.0, indices.1, 0, 0)))
                &&& !target_table.mapping_2m().dom().contains(spec_index2va((indices.0, indices.1, indices.2, 0)))
                &&& !target_table.mapping_4k().dom().contains(target_range.view().spec_index(j))
            };
            &&& ret == if spec_va2index(source_range.start).0 < source_table.kernel_l4_end() || spec_va2index(target_range.start).0 < target_table.kernel_l4_end() { RetValueType::ErrorIpcRangeNotUser }
                else if !(forall|j: int| #![trigger source_range.view().spec_index(j)] 0 <= j < source_range.len ==> {
                    &&& source_table.mapping_4k().dom().contains(source_range.view().spec_index(j))
                    &&& source_table.mapping_4k().spec_index(source_range.view().spec_index(j)).present
                }) { RetValueType::ErrorIpcSourceUnmapped }
                else if !source_table.spec_mapping_4k_va_range_ram(&source_range) { RetValueType::ErrorIpcPageOwnerMismatch }
                else if !target_clear { RetValueType::ErrorVaInUse }
                else { RetValueType::Success }
            &&& ret is ErrorVaInUse ==> target_table.leaves_present() || {
                &&& !(krnl.pt_mp.spec_index(target_pagetable).locking_thread() is Write)
                &&& forall|w: WindowVa| #![trigger va_range_2m_windows(target_range).contains(w)]
                    va_range_2m_windows(target_range).contains(w) && target_table.higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_table.window_leaves_present(w)
            }
            &&& ret is ErrorVaInUse && found is Some ==> {
                let f = found->Some_0;
                &&& pei_valid(f.0) && pei_valid(f.1) && pei_valid(f.2) && pei_valid(f.3)
                &&& spec_l4_index_path_le(target_start, f)
                &&& spec_l4_index_path_le(f, target_end)
                &&& target_table.mapping_4k().dom().contains(spec_index2va(f))
            }
            &&& ret is ErrorVaInUse && found is None ==> target_table.spec_mapping_4k_range_empty(target_start, target_end)
            &&& ret is ErrorVaInUse && found is None ==> target_table.spec_mapping_4k_va_range_empty(target_range.start, target_range.view().spec_index(target_range.len - 1))
        }),
    ensures share_caller_4k_tables_result(kernel_k_to_kernel_u(*krnl), cpu_id, source_range, target_range) == ret,
{
    kernel_cpu_thread_projection_at(krnl, cpu_id, source_process, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr);
    kernel_process_projection_at(krnl, source_process); kernel_process_projection_at(krnl, target_process);
    kernel_l4_end_projection_at(krnl, source_pagetable); kernel_l4_end_projection_at(krnl, target_pagetable);
    let checked = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
    if ret is ErrorVaInUse {
        pagetable_hidden_leaves_only_when_locked_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable); pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
        target_range.wf_implies_view_index_is_start_plus_offset();
        if found is Some {
            let f = found->Some_0;
            let fv = spec_index2va((f.0, f.1, f.2, f.3));
            spec_va_4k_index_roundtrip_at(fv, f.0, f.1, f.2, f.3);
            if !checked.leaves_present() { va_range_2m_windows_contains_window_of_every_va_in_range(target_range); checked.wf_mapping_4k_at(f.0, f.1, f.2, f.3); }
            let start = target_range.start;
            let last = target_range.view()[target_range.len - 1];
            let (s4, s3, s2, s1) = spec_va2index(start);
            let (e4, e3, e2, e1) = spec_va2index(last);
            assert(last == spec_va_add_range(start, (target_range.len - 1) as usize) && spec_va_4k_valid(last) && spec_va_4k_valid(start)) by {
                target_range.wf_implies_view_index_is_start_plus_offset();
            };
            assert(spec_index2va((s4, s3, s2, s1)) == start && spec_index2va((e4, e3, e2, e1)) == last && pei_valid(s4) && pei_valid(s3) && pei_valid(s2) && pei_valid(s1)
                && pei_valid(e4) && pei_valid(e3) && pei_valid(e2) && pei_valid(e1)) by { broadcast use spec_va_4k_valid_index_roundtrip; };
            let (l4i, l3i, l2i, l1i) = f;
            assert(spec_index2va((s4, s3, s2, s1)) <= spec_index2va((l4i, l3i, l2i, l1i)) && spec_index2va((l4i, l3i, l2i, l1i)) <= spec_index2va((e4, e3, e2, e1))
                && (spec_index2va((l4i, l3i, l2i, l1i)) - spec_index2va((s4, s3, s2, s1))) % 4096 == 0) by (bit_vector)
                requires
                    s4 < 512 && s3 < 512 && s2 < 512 && s1 < 512 && e4 < 512 && e3 < 512 && e2 < 512 && e1 < 512 && l4i < 512 && l3i < 512 && l2i < 512 && l1i < 512,
                    s4 < l4i || (s4 == l4i && (s3 < l3i || (s3 == l3i && (s2 < l2i || (s2 == l2i && s1 <= l1i))))),
                    l4i < e4 || (l4i == e4 && (l3i < e3 || (l3i == e3 && (l2i < e2 || (l2i == e2 && l1i <= e1))))),
            ;
            let k = (fv - start) / 4096;
            assert(target_range.view()[k as int] == fv) by { target_range.wf_implies_view_index_is_start_plus_offset(); };
        } else {
            reveal(WholePageTable::spec_mapping_4k_va_range_empty);
            if !checked.leaves_present() { va_range_2m_windows_contains_window_of_first_n_pages(target_range, target_range.len as int); }
        }
    }
    assert(share_caller_4k_tables_result(kernel_k_to_kernel_u(*krnl), cpu_id, source_range, target_range) == ret) by {
        reveal(share_caller_4k_tables_result);
    };
}

/// The cpu, its running thread that shared every page of a caller share, the thread's recorded caller, all write-held, and both page
/// tables read-held on `krnl` give the exit pre.
pub(super) proof fn share_caller_4k_exit_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, source_process: RwLockProcessPtr,
    target_process: RwLockProcessPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot,
)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_pagetable, TypedLockMode::Read),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { .. }),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_origin is ShareCaller4k,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_shared
            == krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_source_range.len,
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        krnl.ctn_mp.dom().contains(krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container),
        krnl.prc_mp.spec_index(target_process).view_rodata().view().owning_container == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        source_process != target_process,
        krnl.prc_mp.dom().contains(source_process),
        krnl.prc_mp.dom().contains(target_process),
        !krnl.prc_mp.spec_index(source_process).view().zombie,
        !krnl.prc_mp.spec_index(target_process).view().zombie,
        krnl.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        krnl.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
    ensures share_caller_4k_exit_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
{
    reveal(share_4k_objects_k); reveal(share_caller_4k_exit_step_pre);
    krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), source_pagetable); krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_pagetable);
    krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), caller_ptr);
    kernel_cpu_thread_projection_at(krnl, cpu_id, source_process, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr);
    share_4k_write_held_implies_share_4k_locked_and_objects_projected(krnl, lctx, cpu_id);
    kernel_pagetable_mappings_projection_at(krnl, source_process); kernel_pagetable_mappings_projection_at(krnl, target_process);
}

/// Releasing both page tables and the windows of both ranges while clearing the running thread's progress (`unlocked`), then unlocking the
/// caller (`caller_unlocked`, related back to `unlocked` by relocking it), then unlocking the cpu, which returns to its trap path, and the
/// running thread is the exit step from `pre`'s projection to `post`.
pub(super) proof fn share_caller_4k_exit_step_from_u(
    pre: &KernelK, unlocked: &KernelK, caller_unlocked: &KernelK, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    source: RwLockProcessPtr, target: RwLockProcessPtr, source_table: RwLockPageTableRoot, target_table: RwLockPageTableRoot, source_windows: Map<WindowVa, LockStateU>,
    target_windows: Map<WindowVa, LockStateU>, op: CpuOpState,
)
    requires
        pre.inv(),
        caller_unlocked.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        thrd_ptr != caller_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { .. }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_proc == target,
        source != target,
        pre.prc_mp.dom().contains(source),
        pre.prc_mp.dom().contains(target),
        !pre.prc_mp.spec_index(source).view().zombie,
        !pre.prc_mp.spec_index(target).view().zombie,
        pre.prc_mp.spec_index(source).view().pagetable == source_table,
        pre.prc_mp.spec_index(target).view().pagetable == target_table,
        pre.pt_mp.dom().contains(source_table),
        pre.pt_mp.dom().contains(target_table),
        source_windows == pagetable_window_locks_after_unlocking_range(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_table).lower.pagetable_window_locks,
            pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_source_range),
        target_windows == pagetable_window_locks_after_unlocking_range(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_table).lower.pagetable_window_locks,
            pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_target_range),
        unlocked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        ({
            let a = kernel_k_to_kernel_u(*pre);
            kernel_k_to_kernel_u(*unlocked) == (KernelU {
                thread_map: a.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: unlocked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] }),
                process_map: a.process_map.insert(source, ProcessU {
                    pagetable: Some(PageTableU { lock_state: a.process_map[source].pagetable->Some_0.lock_state.without_reader(cpu_id), pagetable_window_locks: source_windows,
                        ..a.process_map[source].pagetable->Some_0 }), ..a.process_map[source]
                }).insert(target, ProcessU {
                    pagetable: Some(PageTableU { lock_state: a.process_map[target].pagetable->Some_0.lock_state.without_reader(cpu_id), pagetable_window_locks: target_windows,
                        ..a.process_map[target].pagetable->Some_0 }), ..a.process_map[target]
                }),
                ..a
            })
        }),
        *unlocked == (KernelK { thrd_mp: unlocked.thrd_mp, ..*caller_unlocked }),
        caller_unlocked.thrd_mp.unchanged_except(&unlocked.thrd_mp, caller_ptr),
        caller_unlocked.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        unlocked.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        unlocked.cpu_arr.spec_index(cpu_id).value.lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        ({
            let pre_u = kernel_k_to_kernel_u(*caller_unlocked);
            let lock_state = unlocked.thrd_mp.spec_index(caller_ptr).lock_state_u();
            kernel_k_to_kernel_u(*unlocked) == (KernelU {
                cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state, op: unlocked.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_array[cpu_id as int] }),
                thread_map: pre_u.thread_map.insert(caller_ptr, ThreadU { lock_state, ..pre_u.thread_map.spec_index(caller_ptr) }),
                ..pre_u
            })
        }),
        op == CpuOpState::Trap,
        ({
            let pre_u = kernel_k_to_kernel_u(*caller_unlocked);
            post == (KernelU {
                cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op, ..pre_u.cpu_array[cpu_id as int] }),
                thread_map: pre_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre_u.thread_map[thrd_ptr] }),
                ..pre_u
            })
        }),
    ensures share_caller_4k_exit_step(kernel_k_to_kernel_u(*pre), post, cpu_id),
{
    reveal(share_caller_4k_exit_step);
    let a = kernel_k_to_kernel_u(*pre);
    let m = kernel_k_to_kernel_u(*unlocked);
    let c = kernel_k_to_kernel_u(*caller_unlocked);
    kernel_cpu_thread_projection_at(pre, cpu_id, source, thrd_ptr, None); kernel_thread_projection_at(pre, caller_ptr);
    kernel_cpu_projection_at(caller_unlocked, cpu_id); kernel_thread_projection_at(caller_unlocked, caller_ptr);
    kernel_process_projection_at(pre, source); kernel_process_projection_at(pre, target);
    assert(m.thread_map[caller_ptr] == ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..c.thread_map[caller_ptr] });
    assert_maps_equal!(c.thread_map, m.thread_map.insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..a.thread_map[caller_ptr] }));
    assert_seqs_equal!(c.cpu_array, a.cpu_array);
    assert_maps_equal!(post.thread_map, a.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, syscall_progress: None, ..a.thread_map[thrd_ptr] })
        .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..a.thread_map[caller_ptr] }));
}

/// The checks of a caller share decided on `krnl` with result `tables` are those of `pre`, whose running thread, its recorded caller,
/// both processes, and the mappings and user bound of both page tables `krnl` keeps; with the arguments well formed and the entry checks
/// passed on `pre`, a rejection `ret` by the checks, or in the fill phase by less than three 4K quota of the caller per page after
/// passed checks, is the result in `phase` on `pre`.
pub(super) proof fn share_caller_4k_result_from_k(
    pre: &KernelK, krnl: &KernelK, cpu_id: CpuId, source_va: VAddr, target_va: VAddr, range: usize, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr,
    source_process: RwLockProcessPtr, target_process: RwLockProcessPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, phase: Mmap4kPhase,
    tables: RetValueType, ret: RetValueType,
)
    requires
        pre.inv(),
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        !ipc_pages_args_invalid(source_va, range),
        !ipc_pages_args_invalid(target_va, range),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().state is Running,
        !pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr) && !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.dom().contains(caller_ptr) && !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        source_process != target_process,
        pre.prc_mp.dom().contains(source_process) && !pre.prc_mp.spec_index(source_process).view().zombie,
        pre.prc_mp.dom().contains(target_process) && !pre.prc_mp.spec_index(target_process).view().zombie,
        pre.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        pre.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        pre.pt_mp.dom().contains(source_pagetable) && pre.pt_mp.dom().contains(target_pagetable),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view() == pre.cpu_arr.spec_index(cpu_id).value.view().view(),
        krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view() == pre.thrd_mp.spec_index(thrd_ptr).view(),
        krnl.thrd_mp.spec_index(caller_ptr).view() == pre.thrd_mp.spec_index(caller_ptr).view(),
        krnl.prc_mp == pre.prc_mp,
        krnl.pt_mp.dom().contains(source_pagetable) && krnl.pt_mp.dom().contains(target_pagetable),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).kernel_l4_end() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).kernel_l4_end(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).mapping_4k(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_4k(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_2m(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_1g(),
        share_caller_4k_tables_result(kernel_k_to_kernel_u(*krnl), cpu_id, spec_va_range_4k(source_va, range), spec_va_range_4k(target_va, range)) == tables,
        phase is Read || phase is Fill,
        phase is Read ==> ret == tables && !(tables is Success),
        phase is Fill && !(tables is Success) ==> ret == tables,
        phase is Fill && tables is Success ==> ret is ErrorNoQuota && pre.thrd_mp.spec_index(caller_ptr).view().quota_4k < 3 * range,
    ensures ret == share_caller_4k_syscall_result(kernel_k_to_kernel_u(*pre), cpu_id, source_va, target_va, range, phase),
{
    page_fault_caller_entry_result_from_k(pre, cpu_id, None);
    kernel_cpu_thread_projection_at(pre, cpu_id, source_process, thrd_ptr, None); kernel_cpu_thread_projection_at(krnl, cpu_id, source_process, thrd_ptr, None);
    kernel_thread_projection_at(pre, caller_ptr); kernel_thread_projection_at(krnl, caller_ptr);
    kernel_process_projection_at(pre, source_process); kernel_process_projection_at(krnl, source_process); kernel_process_projection_at(pre, target_process);
    kernel_process_projection_at(krnl, target_process); kernel_l4_end_projection_at(pre, source_pagetable); kernel_l4_end_projection_at(krnl, source_pagetable);
    assert(ret == share_caller_4k_syscall_result(kernel_k_to_kernel_u(*pre), cpu_id, source_va, target_va, range, phase)) by {
        reveal(share_caller_4k_tables_result);
    };
}

/// A rejected read attempt records no projected change and returns its original caller-share result.
pub(super) proof fn share_caller_4k_read_rejection_result_from_k(
    pre: &KernelK, checked: &KernelK, checked_lctx: &LocalContext, post: &KernelK, steps: &KernelSteps, before: Seq<KernelStep>,
    cpu_id: CpuId, source_va: VAddr, target_va: VAddr, range: usize, source_range: VaRange4K, target_range: VaRange4K, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, ctn_ptr: RwLockContainerPtr,
    source_process: RwLockProcessPtr, target_process: RwLockProcessPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, ret: RetValueType, found: Option<(L4Index, L3Index, L2Index, L1Index)>,
)
    requires
        post.inv(),
        kernel_cpu_process_thread_nonlock_fields_unchanged(pre, post),
        kernel_endpoint_nonlock_fields_unchanged(pre.ep_mp, post.ep_mp),
        post.irt.view().owners() == pre.irt.view().owners(),
        post.irt.view().iommu_roots() == pre.irt.view().iommu_roots(),
        post.cpu_tlb.view() == pre.cpu_tlb.view(),
        post.iommu_tlb.view() == pre.iommu_tlb.view(),
        post.cpu_op.view().view() == pre.cpu_op.view().view(),
        kernel_container_nonlock_fields_and_quotas_unchanged(pre, post),
        post.ctn_mp == pre.ctn_mp,
        post.prc_mp == pre.prc_mp,
        post.it_mp == pre.it_mp,
        post.ep_mp == pre.ep_mp,
        forall|p: RwLockThreadPtr| #![trigger post.thrd_mp.spec_index(p)]
            post.thrd_mp.dom().contains(p) && pre.thrd_mp.dom().contains(p) ==> post.thrd_mp.spec_index(p).locking_thread() == pre.thrd_mp.spec_index(p).locking_thread(),
        forall|i: CpuId| #![trigger post.cpu_arr.spec_index(i)]
            index_valid(NUM_CPUS, i) ==> post.cpu_arr.spec_index(i).value.locking_thread() == pre.cpu_arr.spec_index(i).value.locking_thread(),
        post.pt_mp.dom() == pre.pt_mp.dom(),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            pre.pt_mp.dom().contains(p) && p != source_pagetable && p != target_pagetable ==> post.pt_mp.spec_index(p) == pre.pt_mp.spec_index(p),
        forall|p: RwLockPageTableRoot| #![trigger post.pt_mp.spec_index(p)]
            post.pt_mp.dom().contains(p) ==> whole_pagetable(post.pt_mp, post.pt_lower.view(), p).lower.pagetable_window_locks
                == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), p).lower.pagetable_window_locks,
        !(pre.pt_mp.spec_index(source_pagetable).locking_thread() is Write),
        !(pre.pt_mp.spec_index(target_pagetable).locking_thread() is Write),
        pre.pt_mp.spec_index(source_pagetable).locking_thread() is Read ==> !pre.pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_map.dom().is_empty(),
        pre.pt_mp.spec_index(target_pagetable).locking_thread() is Read ==> !pre.pt_mp.spec_index(target_pagetable).locking_thread()->Read_reader_map.dom().is_empty(),
        checked.pt_mp.spec_index(source_pagetable).locking_thread() is Read,
        checked.pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_map.remove(cpu_id) =~= (if pre.pt_mp.spec_index(source_pagetable).locking_thread() is Read {
            pre.pt_mp.spec_index(source_pagetable).locking_thread()->Read_reader_map
        } else { Map::empty() }),
        checked.pt_mp.spec_index(target_pagetable).locking_thread() is Read,
        checked.pt_mp.spec_index(target_pagetable).locking_thread()->Read_reader_map.remove(cpu_id) =~= (if pre.pt_mp.spec_index(target_pagetable).locking_thread() is Read {
            pre.pt_mp.spec_index(target_pagetable).locking_thread()->Read_reader_map
        } else { Map::empty() }),
        post.pt_mp.spec_index(source_pagetable).lock_state_u() == checked.pt_mp.spec_index(source_pagetable).lock_state_u().without_reader(cpu_id),
        post.pt_mp.spec_index(target_pagetable).lock_state_u() == checked.pt_mp.spec_index(target_pagetable).lock_state_u().without_reader(cpu_id),
        pre.inv(),
        checked.inv(),
        index_valid(NUM_CPUS, cpu_id),
        !ipc_pages_args_invalid(source_va, range),
        !ipc_pages_args_invalid(target_va, range),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().state is Running,
        !pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr) && !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.dom().contains(caller_ptr) && !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        source_process != target_process,
        pre.prc_mp.dom().contains(source_process) && !pre.prc_mp.spec_index(source_process).view().zombie,
        pre.prc_mp.dom().contains(target_process) && !pre.prc_mp.spec_index(target_process).view().zombie,
        pre.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        pre.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        pre.pt_mp.dom().contains(source_pagetable) && pre.pt_mp.dom().contains(target_pagetable),
        checked.cpu_arr.spec_index(cpu_id).value.view().view() == pre.cpu_arr.spec_index(cpu_id).value.view().view(),
        checked.thrd_mp.dom().contains(thrd_ptr) && checked.thrd_mp.dom().contains(caller_ptr),
        checked.thrd_mp.spec_index(thrd_ptr).view() == pre.thrd_mp.spec_index(thrd_ptr).view(),
        checked.thrd_mp.spec_index(caller_ptr).view() == pre.thrd_mp.spec_index(caller_ptr).view(),
        checked.prc_mp == pre.prc_mp,
        checked.pt_mp.dom().contains(source_pagetable) && checked.pt_mp.dom().contains(target_pagetable),
        whole_pagetable(checked.pt_mp, checked.pt_lower.view(), source_pagetable).kernel_l4_end() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).kernel_l4_end(),
        whole_pagetable(checked.pt_mp, checked.pt_lower.view(), source_pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).mapping_4k(),
        whole_pagetable(checked.pt_mp, checked.pt_lower.view(), target_pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_4k(),
        whole_pagetable(checked.pt_mp, checked.pt_lower.view(), target_pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_2m(),
        whole_pagetable(checked.pt_mp, checked.pt_lower.view(), target_pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_1g(),
        source_range == spec_va_range_4k(source_va, range),
        target_range == spec_va_range_4k(target_va, range),
        source_range.wf(),
        target_range.wf(),
        target_range.len > 0,
        ({
            let source_table = whole_pagetable(checked.pt_mp, checked.pt_lower.view(), source_pagetable);
            let target_table = whole_pagetable(checked.pt_mp, checked.pt_lower.view(), target_pagetable);
            &&& if spec_va2index(source_range.start).0 < source_table.kernel_l4_end() || spec_va2index(target_range.start).0 < target_table.kernel_l4_end() {
                ret == RetValueType::ErrorIpcRangeNotUser
            } else { share_caller_4k_check_result_k(checked, checked_lctx, &source_range, &target_range, source_pagetable, target_pagetable, ctn_ptr, ret, found) }
            &&& ret is ErrorVaInUse ==> target_table.leaves_present() || {
                &&& !(checked.pt_mp.spec_index(target_pagetable).locking_thread() is Write)
                &&& forall|w: WindowVa| #![trigger va_range_2m_windows(target_range).contains(w)]
                    va_range_2m_windows(target_range).contains(w) && target_table.higher.spec_resolve_mapping_l3(spec_v2l4index(w.va), spec_v2l3index(w.va)) is Some ==> target_table.window_leaves_present(w)
            }
        }),
        !(ret is Success),
        before.len() == 0,
        steps.view() == record_user_view_change(before, kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*post)),
    ensures
        share_caller_4k_syscall_post(kernel_k_to_kernel_u(*pre), steps.view(), cpu_id, source_va, target_va, range, ret),
{
    share_caller_4k_checked_tables_result_from_k(checked, checked_lctx, ctn_ptr, cpu_id, thrd_ptr, caller_ptr, source_process, target_process,
        source_pagetable, target_pagetable, source_range, target_range, ret, found);
    vstd::map::lemma_map_remove_domain(checked.pt_mp.spec_index(target_pagetable).locking_thread()->Read_reader_map, cpu_id);
    kernel_nonlock_fields_and_lock_states_unchanged_implies_u_eq(pre, post);
    share_caller_4k_result_from_k(pre, checked, cpu_id, source_va, target_va, range, thrd_ptr, caller_ptr, source_process, target_process,
        source_pagetable, target_pagetable, Mmap4kPhase::Read, ret, ret);
}

/// The cpu running a live thread whose recorded caller, a live thread of another process of its container, is blocked by the
/// page-fault entry, with the cpu, the thread and the caller unlocked and two valid non-empty user ranges of one length, gives the hold
/// pre on `pre`.
pub(super) proof fn share_caller_4k_hold_step_pre_from_k(
    pre: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, source_process: RwLockProcessPtr, target_process: RwLockProcessPtr,
    source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, source_range: VaRange4K, target_range: VaRange4K,
)
    requires
        pre.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().state is Running,
        !pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_process == Some(source_process),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr) && !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_container),
        pre.thrd_mp.dom().contains(caller_ptr) && caller_ptr != thrd_ptr && !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        source_process != target_process,
        pre.prc_mp.dom().contains(source_process) && !pre.prc_mp.spec_index(source_process).view().zombie,
        pre.prc_mp.dom().contains(target_process) && !pre.prc_mp.spec_index(target_process).view().zombie,
        pre.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        pre.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        pre.pt_mp.dom().contains(source_pagetable) && pre.pt_mp.dom().contains(target_pagetable),
        pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None,
        pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is None,
        pre.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        source_range.wf() && target_range.wf() && source_range.len == target_range.len && source_range.len > 0,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).kernel_l4_end() <= spec_va2index(source_range.start).0,
        whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
    ensures share_caller_4k_hold_step_pre(kernel_k_to_kernel_u(*pre), cpu_id, source_range, target_range),
{
    reveal(share_caller_4k_hold_step_pre);
    kernel_cpu_thread_projection_at(pre, cpu_id, source_process, thrd_ptr, None); kernel_thread_projection_at(pre, caller_ptr);
    kernel_process_projection_at(pre, source_process); kernel_process_projection_at(pre, target_process);
    kernel_l4_end_projection_at(pre, source_pagetable); kernel_l4_end_projection_at(pre, target_pagetable);
}

/// Write-locking the cpu, with the cpu inside its kernel step, and its running thread (`held`), then write-locking the thread's recorded
/// caller (`locked`), whose projection is `post`, is the hold step from `pre`'s projection.
pub(super) proof fn share_caller_4k_hold_step_from_u(
    pre: &KernelK, held: &KernelK, locked: &KernelK, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, target_process: RwLockProcessPtr,
    target_pagetable: RwLockPageTableRoot,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        thrd_ptr != caller_ptr,
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let lock_state = held.thrd_mp.spec_index(thrd_ptr).lock_state_u();
            kernel_k_to_kernel_u(*held) == (KernelU {
                cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state, op: held.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_array[cpu_id as int] }),
                thread_map: pre_u.thread_map.insert(thrd_ptr, ThreadU { lock_state, ..pre_u.thread_map.spec_index(thrd_ptr) }),
                ..pre_u
            })
        }),
        ({
            let a = kernel_k_to_kernel_u(*held);
            let t = a.process_map[target_process].pagetable->Some_0;
            &&& a.thread_map.dom().contains(caller_ptr) && a.thread_map.dom().contains(thrd_ptr)
            &&& a.thread_map[thrd_ptr].syscall_progress == held.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& a.process_map.dom().contains(target_process) && a.process_map[target_process].pagetable is Some
            &&& t.lock_state == held.pt_mp.spec_index(target_pagetable).lock_state_u()
            &&& kernel_k_to_kernel_u(*locked) == (KernelU {
                thread_map: a.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: locked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] })
                    .insert(caller_ptr, ThreadU { lock_state: locked.thrd_mp.spec_index(caller_ptr).lock_state_u(), ..a.thread_map[caller_ptr] }),
                process_map: a.process_map.insert(target_process, ProcessU {
                    pagetable: Some(PageTableU { lock_state: locked.pt_mp.spec_index(target_pagetable).lock_state_u(),
                        pagetable_window_locks: whole_pagetable(locked.pt_mp, locked.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, ..t }), ..a.process_map[target_process]
                }),
                ..a
            })
        }),
        held.thrd_mp.spec_index(thrd_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        held.cpu_op.view().view()[cpu_id as int] == CpuOpState::InStep,
        held.prc_mp.dom().contains(target_process) && !held.prc_mp.spec_index(target_process).view().zombie,
        held.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        held.pt_mp.dom().contains(target_pagetable),
        locked.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        locked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == held.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
        locked.pt_mp == held.pt_mp,
        locked.pt_lower == held.pt_lower,
        kernel_k_to_kernel_u(*locked) == post,
    ensures share_caller_4k_hold_step(kernel_k_to_kernel_u(*pre), post, cpu_id),
{
    reveal(share_caller_4k_hold_step);
    kernel_cpu_projection_at(pre, cpu_id); kernel_thread_projection_at(pre, thrd_ptr);
    kernel_process_projection_at(held, target_process);
    let a = kernel_k_to_kernel_u(*pre);
    let h = kernel_k_to_kernel_u(*held);
    let l = kernel_k_to_kernel_u(*locked);
    assert_maps_equal!(l.process_map, h.process_map);
    assert_maps_equal!(l.thread_map, a.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..a.thread_map[thrd_ptr] })
        .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..a.thread_map[caller_ptr] }));
}

/// The entry checks passed on `pre`, the checks under both page tables on `krnl` with result `Success` (`krnl` keeping the running thread,
/// its recorded caller, both processes, and the mappings and user bound of both page tables), both page tables not write-locked and the
/// existing windows of both ranges unlocked on `pre`, and every target page resolving to an L1 page on `krnl` give the enter pre to read
/// on `pre` with the cpu, the thread and the caller unlocked, and the enter pre to fill with all three write-held by this cpu, the caller
/// recording no progress, the caller's page table unlocked, and three 4K quota of the caller per page or every target page resolving to
/// an L1 page.
pub(super) proof fn share_caller_4k_enter_step_pre_from_k(
    pre: &KernelK, krnl: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, source_process: RwLockProcessPtr, target_process: RwLockProcessPtr,
    source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, source_range: VaRange4K, target_range: VaRange4K, phase: Mmap4kPhase,
)
    requires
        pre.inv(),
        krnl.inv(),
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().state is Running,
        !pre.cpu_arr.spec_index(cpu_id).value.being_killed(),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_process == Some(source_process),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr) && !pre.thrd_mp.spec_index(thrd_ptr).being_killed(),
        pre.thrd_mp.spec_index(thrd_ptr).view().state == (ThreadState::RUNNING { cpu_id }),
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        pre.ctn_mp.dom().contains(pre.thrd_mp.spec_index(thrd_ptr).view().owning_container),
        pre.thrd_mp.dom().contains(caller_ptr) && caller_ptr != thrd_ptr && !pre.thrd_mp.spec_index(caller_ptr).being_killed(),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(caller_ptr).view().callee == Some(thrd_ptr),
        pre.thrd_mp.spec_index(caller_ptr).view().owning_container == pre.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        source_process != target_process,
        pre.prc_mp.dom().contains(source_process) && !pre.prc_mp.spec_index(source_process).view().zombie,
        pre.prc_mp.dom().contains(target_process) && !pre.prc_mp.spec_index(target_process).view().zombie,
        pre.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        pre.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        pre.pt_mp.dom().contains(source_pagetable) && pre.pt_mp.dom().contains(target_pagetable),
        phase is Read || phase is Fill,
        phase is Read ==> pre.cpu_arr.spec_index(cpu_id).value.locking_thread() is None && pre.thrd_mp.spec_index(thrd_ptr).locking_thread() is None
            && pre.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        phase is Fill ==> pre.cpu_arr.spec_index(cpu_id).value.lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id })
            && pre.thrd_mp.spec_index(thrd_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id })
            && pre.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        phase is Fill ==> pre.pt_mp.spec_index(target_pagetable).locking_thread() is None,
        phase is Fill ==> pre.thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        !(pre.pt_mp.spec_index(source_pagetable).locking_thread() is Write),
        !(pre.pt_mp.spec_index(target_pagetable).locking_thread() is Write),
        pagetable_range_windows_unlocked(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).lower.pagetable_window_locks, source_range),
        pagetable_range_windows_unlocked(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, target_range),
        source_range.wf() && target_range.wf() && source_range.len == target_range.len && source_range.len > 0,
        krnl.cpu_arr.spec_index(cpu_id).value.view().view() == pre.cpu_arr.spec_index(cpu_id).value.view().view(),
        krnl.thrd_mp.dom().contains(thrd_ptr) && krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view() == pre.thrd_mp.spec_index(thrd_ptr).view(),
        krnl.thrd_mp.spec_index(caller_ptr).view() == pre.thrd_mp.spec_index(caller_ptr).view(),
        krnl.prc_mp == pre.prc_mp,
        krnl.pt_mp.dom().contains(source_pagetable) && krnl.pt_mp.dom().contains(target_pagetable),
        krnl.pt_mp.spec_index(source_pagetable).view().higher == pre.pt_mp.spec_index(source_pagetable).view().higher,
        krnl.pt_mp.spec_index(target_pagetable).view().higher == pre.pt_mp.spec_index(target_pagetable).view().higher,
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), source_pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).mapping_4k(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_4k() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_4k(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_2m() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_2m(),
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).mapping_1g() == whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).mapping_1g(),
        share_caller_4k_tables_result(kernel_k_to_kernel_u(*krnl), cpu_id, source_range, target_range) is Success,
        phase is Read ==> forall|j: int| #![trigger target_range.view()[j]] 0 <= j < target_range.len
            ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(target_range.view()[j]), spec_v2l3index(target_range.view()[j]), spec_v2l2index(target_range.view()[j])) is Some,
        phase is Fill ==> pre.thrd_mp.spec_index(caller_ptr).view().quota_4k >= 3 * target_range.len || forall|j: int| #![trigger target_range.view()[j]] 0 <= j < target_range.len
            ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(target_range.view()[j]), spec_v2l3index(target_range.view()[j]), spec_v2l2index(target_range.view()[j])) is Some,
    ensures
        share_caller_4k_enter_step_pre(kernel_k_to_kernel_u(*pre), cpu_id, source_range, target_range, phase),
        ({
            let u = kernel_k_to_kernel_u(*pre);
            phase is Fill && pre.thrd_mp.spec_index(caller_ptr).view().quota_4k >= 3 * target_range.len
                ==> u.thread_map[u.thread_map[u.cpu_array[cpu_id as int].current_thread->Some_0].caller->Some_0].quota_4k >= 3 * target_range.len
        }),
{
    reveal(share_caller_4k_enter_step_pre);
    kernel_cpu_thread_projection_at(pre, cpu_id, source_process, thrd_ptr, None); kernel_thread_projection_at(pre, caller_ptr);
    kernel_process_projection_at(pre, source_process); kernel_process_projection_at(pre, target_process);
    kernel_cpu_thread_projection_at(krnl, cpu_id, source_process, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr);
    kernel_process_projection_at(krnl, source_process); kernel_process_projection_at(krnl, target_process);
    kernel_l4_end_projection_at(pre, source_pagetable); kernel_l4_end_projection_at(krnl, source_pagetable);
    let checked = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
    let table = whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable);
    assert(share_caller_4k_enter_step_pre(kernel_k_to_kernel_u(*pre), cpu_id, source_range, target_range, phase)) by {
        reveal(share_caller_4k_tables_result);
        if forall|j: int| #![trigger target_range.view()[j]] 0 <= j < target_range.len
            ==> checked.spec_resolve_mapping_l2(spec_v2l4index(target_range.view()[j]), spec_v2l3index(target_range.view()[j]), spec_v2l2index(target_range.view()[j])) is Some {
            kernel_l4_end_projection_at(pre, target_pagetable); kernel_l4_end_projection_at(krnl, target_pagetable);
            pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable); pagetable_lower_wf_at(pre.pt_mp, pre.pt_lower.view(), target_pagetable);
            checked.range_pages_resolve_l1_implies_range_windows_exist(target_range);
            table.range_windows_linked_implies_pagetable_range_windows_exist(target_range);
        }
    };
}

/// Write-locking the cpu, with the cpu inside its kernel step, and its running thread (`held`), then write-locking the thread's recorded
/// caller (`locked`), then read-locking both page tables with the existing windows of both ranges and starting the running thread's share
/// (`entered`) is the enter step to read from `pre`'s projection.
pub(super) proof fn share_caller_4k_enter_step_from_u(
    pre: &KernelK, held: &KernelK, locked: &KernelK, entered: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, source_process: RwLockProcessPtr,
    target_process: RwLockProcessPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, source_range: VaRange4K, target_range: VaRange4K,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr) && pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        thrd_ptr != caller_ptr,
        source_process != target_process,
        pre.prc_mp.dom().contains(source_process) && !pre.prc_mp.spec_index(source_process).view().zombie,
        pre.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        pre.pt_mp.dom().contains(source_pagetable),
        held.prc_mp == pre.prc_mp,
        held.pt_mp == pre.pt_mp,
        held.pt_lower == pre.pt_lower,
        ({
            let pre_u = kernel_k_to_kernel_u(*pre);
            let lock_state = held.thrd_mp.spec_index(thrd_ptr).lock_state_u();
            kernel_k_to_kernel_u(*held) == (KernelU {
                cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state, op: held.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_array[cpu_id as int] }),
                thread_map: pre_u.thread_map.insert(thrd_ptr, ThreadU { lock_state, ..pre_u.thread_map.spec_index(thrd_ptr) }),
                ..pre_u
            })
        }),
        ({
            let a = kernel_k_to_kernel_u(*held);
            let t = a.process_map[target_process].pagetable->Some_0;
            &&& a.thread_map.dom().contains(caller_ptr) && a.thread_map.dom().contains(thrd_ptr)
            &&& a.thread_map[thrd_ptr].syscall_progress == held.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& a.process_map.dom().contains(target_process) && a.process_map[target_process].pagetable is Some
            &&& t.lock_state == held.pt_mp.spec_index(target_pagetable).lock_state_u()
            &&& kernel_k_to_kernel_u(*locked) == (KernelU {
                thread_map: a.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: locked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] })
                    .insert(caller_ptr, ThreadU { lock_state: locked.thrd_mp.spec_index(caller_ptr).lock_state_u(), ..a.thread_map[caller_ptr] }),
                process_map: a.process_map.insert(target_process, ProcessU {
                    pagetable: Some(PageTableU { lock_state: locked.pt_mp.spec_index(target_pagetable).lock_state_u(),
                        pagetable_window_locks: whole_pagetable(locked.pt_mp, locked.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, ..t }), ..a.process_map[target_process]
                }),
                ..a
            })
        }),
        held.thrd_mp.spec_index(thrd_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        held.cpu_op.view().view()[cpu_id as int] == CpuOpState::InStep,
        held.prc_mp.dom().contains(target_process) && !held.prc_mp.spec_index(target_process).view().zombie,
        held.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        held.pt_mp.dom().contains(target_pagetable),
        locked.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        locked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == held.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
        locked.pt_mp == held.pt_mp,
        locked.pt_lower == held.pt_lower,
        entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range, target_range, shared: 0, directory: Mmap4kDirectory::None,
            origin: Share4kOrigin::ShareCaller4k }),
        whole_pagetable(entered.pt_mp, entered.pt_lower.view(), source_pagetable).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).lower.pagetable_window_locks, source_range, cpu_id),
        whole_pagetable(entered.pt_mp, entered.pt_lower.view(), target_pagetable).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, target_range, cpu_id),
        ({
            let a = kernel_k_to_kernel_u(*locked);
            &&& a.thread_map.dom().contains(thrd_ptr)
            &&& a.thread_map[thrd_ptr].syscall_progress == locked.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*entered) == (KernelU {
                thread_map: a.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] }),
                process_map: a.process_map.insert(source_process, ProcessU {
                    pagetable: Some(PageTableU { lock_state: a.process_map[source_process].pagetable->Some_0.lock_state.with_reader(cpu_id),
                        pagetable_window_locks: whole_pagetable(entered.pt_mp, entered.pt_lower.view(), source_pagetable).lower.pagetable_window_locks, ..a.process_map[source_process].pagetable->Some_0 }),
                    ..a.process_map[source_process]
                }).insert(target_process, ProcessU {
                    pagetable: Some(PageTableU { lock_state: if false { LockStateU::WriteLocked { writer: cpu_id } } else { a.process_map[target_process].pagetable->Some_0.lock_state.with_reader(cpu_id) },
                        pagetable_window_locks: whole_pagetable(entered.pt_mp, entered.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, ..a.process_map[target_process].pagetable->Some_0 }),
                    ..a.process_map[target_process]
                }),
                ..a
            })
        }),
    ensures share_caller_4k_enter_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*entered), cpu_id, source_range, target_range, Mmap4kPhase::Read),
{
    reveal(share_caller_4k_enter_step);
    kernel_cpu_projection_at(pre, cpu_id); kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(pre, caller_ptr);
    kernel_process_projection_at(held, source_process); kernel_process_projection_at(held, target_process);
    let a = kernel_k_to_kernel_u(*pre);
    let h = kernel_k_to_kernel_u(*held);
    let l = kernel_k_to_kernel_u(*locked);
    assert_maps_equal!(l.process_map, h.process_map);
    let e = kernel_k_to_kernel_u(*entered);
    let thread = a.thread_map[thrd_ptr];
    assert_maps_equal!(e.thread_map, a.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, syscall_progress: entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(),
        ..thread }).insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..a.thread_map[caller_ptr] }));
}

/// Read-locking the running thread's page table and write-locking the caller's with the existing windows of both ranges and starting the
/// running thread's share (`entered`) after the hold step, with the cpu, the thread and the caller write-held by this cpu and the cpu
/// inside its kernel step on `pre`, is the enter step to fill from `pre`'s projection.
pub(super) proof fn share_caller_4k_fill_enter_step_from_u(
    pre: &KernelK, entered: &KernelK, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, source_process: RwLockProcessPtr, target_process: RwLockProcessPtr,
    source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, source_range: VaRange4K, target_range: VaRange4K,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.thrd_mp.dom().contains(thrd_ptr) && pre.thrd_mp.dom().contains(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        pre.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        thrd_ptr != caller_ptr,
        source_process != target_process,
        pre.prc_mp.dom().contains(source_process) && !pre.prc_mp.spec_index(source_process).view().zombie,
        pre.prc_mp.dom().contains(target_process) && !pre.prc_mp.spec_index(target_process).view().zombie,
        pre.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        pre.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        pre.pt_mp.dom().contains(source_pagetable) && pre.pt_mp.dom().contains(target_pagetable),
        pre.cpu_arr.spec_index(cpu_id).value.lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.cpu_op.view().view()[cpu_id as int] == CpuOpState::InStep,
        pre.thrd_mp.spec_index(thrd_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() == Some(SyscallProgress::Share4k { source_range, target_range, shared: 0, directory: Mmap4kDirectory::None,
            origin: Share4kOrigin::ShareCaller4k }),
        whole_pagetable(entered.pt_mp, entered.pt_lower.view(), source_pagetable).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), source_pagetable).lower.pagetable_window_locks, source_range, cpu_id),
        whole_pagetable(entered.pt_mp, entered.pt_lower.view(), target_pagetable).lower.pagetable_window_locks
            == pagetable_window_locks_after_locking_range(whole_pagetable(pre.pt_mp, pre.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, target_range, cpu_id),
        ({
            let a = kernel_k_to_kernel_u(*pre);
            &&& a.thread_map.dom().contains(thrd_ptr)
            &&& a.thread_map[thrd_ptr].syscall_progress == pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()
            &&& kernel_k_to_kernel_u(*entered) == (KernelU {
                thread_map: a.thread_map.insert(thrd_ptr, ThreadU { syscall_progress: entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] }),
                process_map: a.process_map.insert(source_process, ProcessU {
                    pagetable: Some(PageTableU { lock_state: a.process_map[source_process].pagetable->Some_0.lock_state.with_reader(cpu_id),
                        pagetable_window_locks: whole_pagetable(entered.pt_mp, entered.pt_lower.view(), source_pagetable).lower.pagetable_window_locks, ..a.process_map[source_process].pagetable->Some_0 }),
                    ..a.process_map[source_process]
                }).insert(target_process, ProcessU {
                    pagetable: Some(PageTableU { lock_state: if true { LockStateU::WriteLocked { writer: cpu_id } } else { a.process_map[target_process].pagetable->Some_0.lock_state.with_reader(cpu_id) },
                        pagetable_window_locks: whole_pagetable(entered.pt_mp, entered.pt_lower.view(), target_pagetable).lower.pagetable_window_locks, ..a.process_map[target_process].pagetable->Some_0 }),
                    ..a.process_map[target_process]
                }),
                ..a
            })
        }),
    ensures share_caller_4k_enter_step(kernel_k_to_kernel_u(*pre), kernel_k_to_kernel_u(*entered), cpu_id, source_range, target_range, Mmap4kPhase::Fill),
{
    reveal(share_caller_4k_enter_step);
    let a = kernel_k_to_kernel_u(*pre);
    kernel_cpu_projection_at(pre, cpu_id); kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(pre, caller_ptr);
    kernel_process_projection_at(pre, source_process); kernel_process_projection_at(pre, target_process);
    assert_seqs_equal!(a.cpu_array, a.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, op: CpuOpState::InStep, ..a.cpu_array[cpu_id as int] }));
    assert_maps_equal!(kernel_k_to_kernel_u(*entered).thread_map, a.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id },
        syscall_progress: entered.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view(), ..a.thread_map[thrd_ptr] })
        .insert(caller_ptr, ThreadU { lock_state: LockStateU::WriteLocked { writer: cpu_id }, ..a.thread_map[caller_ptr] }));
}

/// The cpu, its running thread that starts a caller share at its first page, and the thread's recorded caller, all write-held, the running
/// thread's page table read-held and the caller's write-held on `krnl`, with every target page resolving to an L1 page, give the downgrade
/// pre, whose target is the caller's process.
pub(super) proof fn share_caller_4k_downgrade_step_pre_from_k(
    krnl: &KernelK, lctx: &LocalContext, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, source_process: RwLockProcessPtr,
    target_process: RwLockProcessPtr, source_pagetable: RwLockPageTableRoot, target_pagetable: RwLockPageTableRoot, target_range: VaRange4K,
)
    requires
        krnl.inv(),
        typed_lock_maps_aligned(krnl, lctx),
        index_valid(NUM_CPUS, cpu_id),
        lctx.cpu_id() == cpu_id,
        typed_lock_map_contains_mode(lctx.cpu_lock_map(), cpu_id, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), thrd_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.thread_lock_map(), caller_ptr, TypedLockMode::Write),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), source_pagetable, TypedLockMode::Read),
        typed_lock_map_contains_mode(lctx.pagetable_lock_map(), target_pagetable, TypedLockMode::Write),
        krnl.thrd_mp.dom().contains(thrd_ptr),
        krnl.thrd_mp.dom().contains(caller_ptr),
        krnl.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() matches Some(SyscallProgress::Share4k { .. }),
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_origin is ShareCaller4k,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_shared == 0,
        krnl.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view()->Some_0->Share4k_target_range == target_range,
        krnl.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        krnl.thrd_mp.spec_index(thrd_ptr).view().owning_proc == source_process,
        krnl.thrd_mp.spec_index(caller_ptr).view().owning_proc == target_process,
        krnl.ctn_mp.dom().contains(krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container),
        krnl.prc_mp.spec_index(target_process).view_rodata().view().owning_container == krnl.thrd_mp.spec_index(thrd_ptr).view().owning_container,
        source_process != target_process,
        krnl.prc_mp.dom().contains(source_process),
        krnl.prc_mp.dom().contains(target_process),
        !krnl.prc_mp.spec_index(source_process).view().zombie,
        !krnl.prc_mp.spec_index(target_process).view().zombie,
        krnl.prc_mp.spec_index(source_process).view().pagetable == source_pagetable,
        krnl.prc_mp.spec_index(target_process).view().pagetable == target_pagetable,
        target_range.wf(),
        target_range.len > 0,
        whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).kernel_l4_end() <= spec_va2index(target_range.start).0,
        forall|j: int| #![trigger target_range.view()[j]] 0 <= j < target_range.len
            ==> whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable).spec_resolve_mapping_l2(spec_v2l4index(target_range.view()[j]), spec_v2l3index(target_range.view()[j]), spec_v2l2index(target_range.view()[j])) is Some,
    ensures
        share_caller_4k_downgrade_step_pre(kernel_k_to_kernel_u(*krnl), cpu_id),
        share_4k_objects(kernel_k_to_kernel_u(*krnl), cpu_id).target == target_process,
{
    reveal(share_4k_objects_k); reveal(share_caller_4k_downgrade_step_pre);
    krnl.pt_mp.typed_lock_map_aligned_read_at(lctx.pagetable_lock_map(), lctx.thread_id(), source_pagetable); krnl.pt_mp.typed_lock_map_aligned_write_at(lctx.pagetable_lock_map(), lctx.thread_id(), target_pagetable);
    krnl.thrd_mp.typed_lock_map_aligned_write_at(lctx.thread_lock_map(), lctx.thread_id(), caller_ptr);
    kernel_cpu_thread_projection_at(krnl, cpu_id, source_process, thrd_ptr, None); kernel_thread_projection_at(krnl, caller_ptr); kernel_process_projection_at(krnl, target_process);
    share_4k_write_held_implies_share_4k_locked_and_objects_projected(krnl, lctx, cpu_id);
    kernel_pagetable_mappings_projection_at(krnl, source_process);
    let table = whole_pagetable(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
    pagetable_lower_wf_at(krnl.pt_mp, krnl.pt_lower.view(), target_pagetable);
    table.range_pages_resolve_l1_implies_range_windows_exist(target_range);
    table.range_windows_linked_implies_pagetable_range_windows_exist(target_range);
}

/// Turning the write lock on the page table of the caller's process `target` into a read lock of cpu `cpu_id` with everything else kept
/// is the downgrade step on `pre`/`post`.
pub(super) proof fn share_caller_4k_downgrade_step_from_u(pre: KernelU, post: KernelU, cpu_id: CpuId, target: RwLockProcessPtr)
    requires
        share_4k_objects(pre, cpu_id).target == target,
        post == (KernelU {
            process_map: pre.process_map.insert(target, ProcessU {
                pagetable: Some(PageTableU { lock_state: pre.process_map[target].pagetable->Some_0.lock_state.with_reader(cpu_id), ..pre.process_map[target].pagetable->Some_0 }), ..pre.process_map[target]
            }),
            ..pre
        }),
    ensures share_caller_4k_downgrade_step(pre, post, cpu_id),
{ reveal(share_caller_4k_downgrade_step); }

/// The downgrade step recorded after the steps from `start` on, each a share or downgrade step, is pushed, since it changes the lock mode
/// of the caller's page table, and keeps every step from `start` on a share or downgrade step.
pub(super) proof fn share_caller_4k_trace_downgrade_step(steps: &KernelSteps, before: Seq<KernelStep>, start: int, pre: KernelU, post: KernelU, cpu_id: CpuId)
    requires
        0 <= start <= before.len(),
        forall|j: int| #![trigger before[j]] start <= j < before.len()
            ==> share_4k_range_step(before[j], cpu_id) || share_caller_4k_downgrade_step_pre(before[j].old_u, cpu_id) && share_caller_4k_downgrade_step(before[j].old_u, before[j].new_u, cpu_id),
        steps.view() == record_user_view_change(before, pre, post),
        share_caller_4k_downgrade_step_pre(pre, cpu_id),
        share_caller_4k_downgrade_step(pre, post, cpu_id),
    ensures
        steps.view() == before.push(KernelStep { old_u: pre, new_u: post }),
        forall|j: int| #![trigger steps.view()[j]] 0 <= j < before.len() ==> steps.view()[j] == before[j],
        forall|j: int| #![trigger steps.view()[j]] start <= j < steps.view().len()
            ==> share_4k_range_step(steps.view()[j], cpu_id) || share_caller_4k_downgrade_step_pre(steps.view()[j].old_u, cpu_id) && share_caller_4k_downgrade_step(steps.view()[j].old_u, steps.view()[j].new_u, cpu_id),
{
    let target = share_4k_objects(pre, cpu_id).target;
    assert(post.process_map[target].pagetable->Some_0.lock_state != pre.process_map[target].pagetable->Some_0.lock_state) by {
        reveal(share_caller_4k_downgrade_step_pre); reveal(share_caller_4k_downgrade_step);
    };
}

/// Releasing both page tables with their exact lock modes and windows restored (`unlocked`, whose projection is `pre`'s), then unlocking
/// the caller (`caller_unlocked`, related back to `unlocked` by relocking it), then unlocking the cpu, which returns to its trap path, and
/// the running thread, all three write-held by this cpu with no progress recorded on `pre` and the caller waiting for its page fault
/// reply, is the release step from `pre`'s projection to `post`.
pub(super) proof fn share_caller_4k_release_step_from_u(
    pre: &KernelK, unlocked: &KernelK, caller_unlocked: &KernelK, post: KernelU, cpu_id: CpuId, thrd_ptr: RwLockThreadPtr, caller_ptr: RwLockThreadPtr, op: CpuOpState,
)
    requires
        index_valid(NUM_CPUS, cpu_id),
        pre.cpu_arr.spec_index(cpu_id).value.view().view().current_thread == Some(thrd_ptr),
        pre.cpu_arr.spec_index(cpu_id).value.lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thrd_mp.dom().contains(thrd_ptr),
        pre.thrd_mp.dom().contains(caller_ptr),
        thrd_ptr != caller_ptr,
        pre.thrd_mp.spec_index(thrd_ptr).view().caller == Some(caller_ptr),
        pre.thrd_mp.spec_index(thrd_ptr).view().syscall_progress.view() is None,
        pre.thrd_mp.spec_index(thrd_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        pre.thrd_mp.spec_index(caller_ptr).view().state == (ThreadState::WAITING_REPLY { in_interrupt: true }),
        pre.thrd_mp.spec_index(caller_ptr).view().syscall_progress.view() is None,
        kernel_k_to_kernel_u(*pre) == kernel_k_to_kernel_u(*unlocked),
        *unlocked == (KernelK { thrd_mp: unlocked.thrd_mp, ..*caller_unlocked }),
        caller_unlocked.thrd_mp.unchanged_except(&unlocked.thrd_mp, caller_ptr),
        caller_unlocked.thrd_mp.spec_index(caller_ptr).locking_thread() is None,
        unlocked.thrd_mp.spec_index(caller_ptr).lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        unlocked.cpu_arr.spec_index(cpu_id).value.lock_state_u() == (LockStateU::WriteLocked { writer: cpu_id }),
        ({
            let pre_u = kernel_k_to_kernel_u(*caller_unlocked);
            let lock_state = unlocked.thrd_mp.spec_index(caller_ptr).lock_state_u();
            kernel_k_to_kernel_u(*unlocked) == (KernelU {
                cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state, op: unlocked.cpu_op.view().view()[cpu_id as int], ..pre_u.cpu_array[cpu_id as int] }),
                thread_map: pre_u.thread_map.insert(caller_ptr, ThreadU { lock_state, ..pre_u.thread_map.spec_index(caller_ptr) }),
                ..pre_u
            })
        }),
        op == CpuOpState::Trap,
        ({
            let pre_u = kernel_k_to_kernel_u(*caller_unlocked);
            post == (KernelU {
                cpu_array: pre_u.cpu_array.update(cpu_id as int, CpuU { lock_state: LockStateU::Unlocked, op, ..pre_u.cpu_array[cpu_id as int] }),
                thread_map: pre_u.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..pre_u.thread_map[thrd_ptr] }),
                ..pre_u
            })
        }),
    ensures
        share_caller_4k_release_step_pre(kernel_k_to_kernel_u(*pre), cpu_id),
        share_caller_4k_release_step(kernel_k_to_kernel_u(*pre), post, cpu_id),
{
    reveal(share_caller_4k_release_step_pre); reveal(share_caller_4k_release_step);
    let a = kernel_k_to_kernel_u(*pre);
    let c = kernel_k_to_kernel_u(*caller_unlocked);
    kernel_cpu_projection_at(pre, cpu_id); kernel_thread_projection_at(pre, thrd_ptr); kernel_thread_projection_at(pre, caller_ptr);
    kernel_cpu_projection_at(caller_unlocked, cpu_id); kernel_thread_projection_at(caller_unlocked, caller_ptr);
    assert_seqs_equal!(c.cpu_array, a.cpu_array);
    assert_maps_equal!(post.thread_map, a.thread_map.insert(thrd_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..a.thread_map[thrd_ptr] })
        .insert(caller_ptr, ThreadU { lock_state: LockStateU::Unlocked, ..a.thread_map[caller_ptr] }));
}
} // verus!
