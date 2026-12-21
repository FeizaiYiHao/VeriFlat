//! User-side syscall stubs for VeriFlat.
//!
//! Syscall ABI (see `kernel/src/syscalls/mod.rs`):
//!
//! | Register | User            | Kernel handler        |
//! |----------|-----------------|-----------------------|
//! | rax      | syscall number  | return value          |
//! | rdi      | arg #1          | arg #1                |
//! | rsi      | arg #2          | arg #2 / return #3    |
//! | rdx      | arg #3          | arg #3 / return #2    |
//! | r8       | arg #4          | arg #4                |
//! | r9       | arg #5          | arg #5                |
//! | r12      | arg #6          | read from the frame   |
//! | r13      | arg #7          | read from the frame   |
//! | r14      | arg #8          | read from the frame   |
//!
//! Return values: `rax >= 0` is a success value (`Success` is 0). A model error is
//! `-(MODEL_ERROR_BASE + i)` where `i` is the variant's code (the kernel's `error_index`); `-1` and
//! `-2` are trap-layer errors (see `error_name`). Pair and triple results put the second and
//! third values in `rdx` and `rsi`.

#![no_std]

pub mod logger;
pub mod pager;

use core::arch::asm;

pub use logger::init_logging;

/// Syscall numbers lie below this bound.
pub const MAX_SYSCALLS: usize = 128;

// ---- trap-layer only (not part of the verified model) ----
pub const NR_DEBUG_PRINT: usize = 0;
pub const NR_DEBUG_EXIT: usize = 1;
/// The B/D/F of the kernel's DMA test device (`bus << 8 | device << 3 | function`).
pub const NR_DEBUG_DMA_DEVICE: usize = 28;
/// DMA probe: argument 0 reads RAM to EDU, 1 writes EDU to RAM; returns the fault reason or 0.
pub const NR_DEBUG_DMA_PROBE: usize = 29;
/// Returns 0 at once; with a nonzero argument the return goes through `iretq` instead of `sysretq`.
pub const NR_DEBUG_NULL: usize = 36;
/// Reads the loader's record of a PCI function (see `sys_pci_info`).
pub const NR_PCI_INFO: usize = 55;
/// Reads the loader's BAR slot `i` (see `sys_pci_bar`); `i` is also the kernel's BAR-table index.
pub const NR_PCI_BAR: usize = 56;
// ---- verified entries (SystemCalls.md section 14) ----
pub const NR_ALLOC_QUOTA_4K: usize = 2;
pub const NR_SCHEDULE: usize = 3;
pub const NR_CPU_OFFLINE_REQUEST: usize = 4;
pub const NR_CPU_ONLINE: usize = 5;
pub const NR_NEW_THREAD: usize = 6;
pub const NR_NEW_THREAD_WITH_ENDPOINT: usize = 7;
pub const NR_MMAP_4K: usize = 8;
pub const NR_UNMAP_4K: usize = 9;
pub const NR_NEW_PROCESS: usize = 10;
pub const NR_NEW_PROCESS_WITH_ENDPOINT: usize = 11;
pub const NR_NEW_PROCESS_WITH_IOMMU_AND_ENDPOINT: usize = 12;
pub const NR_NEW_CONTAINER: usize = 13;
pub const NR_SEND_EMPTY: usize = 14;
pub const NR_RECEIVE_EMPTY: usize = 15;
pub const NR_SEND_EMPTY_NO_BLOCK: usize = 16;
pub const NR_RECEIVE_EMPTY_NO_BLOCK: usize = 17;
pub const NR_SEND_CPU: usize = 18;
pub const NR_RECEIVE_CPU: usize = 19;
pub const NR_SEND_PCI: usize = 20;
pub const NR_RECEIVE_PCI: usize = 21;
pub const NR_SEND_ENDPOINT: usize = 22;
pub const NR_RECEIVE_ENDPOINT: usize = 23;
pub const NR_SEND_PAGES: usize = 24;
pub const NR_RECEIVE_PAGES: usize = 25;
pub const NR_PCI_ATTACH_DMA: usize = 26;
pub const NR_ALLOC_THREAD_QUOTA_4K: usize = 27;
pub const NR_ALLOC_QUOTA_2M: usize = 30;
pub const NR_ALLOC_THREAD_QUOTA_2M: usize = 31;
pub const NR_NEW_CONTAINER_WITH_ENDPOINT: usize = 32;
pub const NR_CPU_OFFLINE_REQUEST_CHILD: usize = 33;
pub const NR_CPU_ONLINE_CHILD: usize = 34;
pub const NR_NEW_ENDPOINT: usize = 35;
pub const NR_CALL: usize = 37;
pub const NR_CALL_USIZE: usize = 38;
pub const NR_RECEIVE_CALL: usize = 39;
pub const NR_REPLY_AND_RECEIVE: usize = 40;
pub const NR_REPLY_AND_RECEIVE_USIZE: usize = 41;
pub const NR_THREAD_EXIT: usize = 42;
pub const NR_KILL_PROCESS: usize = 43;
pub const NR_KILL_CONTAINER: usize = 44;
pub const NR_IOMMU_MAP_4K: usize = 45;
pub const NR_IOMMU_UNMAP_4K: usize = 46;
pub const NR_MMAP_2M: usize = 47;
pub const NR_UNMAP_2M: usize = 48;
pub const NR_MMAP_1G: usize = 49;
pub const NR_UNMAP_1G: usize = 50;
pub const NR_ALLOC_QUOTA_1G: usize = 51;
pub const NR_ALLOC_THREAD_QUOTA_1G: usize = 52;
pub const NR_MERGE_2M: usize = 53;
pub const NR_SPLIT_2M: usize = 54;
pub const NR_PCI_CLAIM: usize = 57;
pub const NR_MAP_PCI_BAR_4K: usize = 58;
pub const NR_MAP_PCI_BAR_2M: usize = 59;
pub const NR_UNMAP_PCI_BAR_4K: usize = 60;
pub const NR_UNMAP_PCI_BAR_2M: usize = 61;
pub const NR_REPLY: usize = 62;
pub const NR_REPLY_USIZE: usize = 63;
pub const NR_SET_PAGER: usize = 64;
pub const NR_SHARE_CALLER_4K: usize = 65;
pub const NR_UNMAP_CALLER_4K: usize = 66;
pub const NR_CALLER_PCID: usize = 67;
pub const NR_NEW_PROCESS_SHARE_PCID: usize = 74;
pub const NR_RETURN_QUOTA_4K: usize = 75;
pub const NR_RETURN_QUOTA_2M: usize = 76;
pub const NR_RETURN_QUOTA_1G: usize = 77;
pub const NR_RETURN_THREAD_QUOTA_4K: usize = 78;
pub const NR_RETURN_THREAD_QUOTA_2M: usize = 79;
pub const NR_RETURN_THREAD_QUOTA_1G: usize = 80;
/// The `set_pager` argument that removes the pager endpoint.
pub const NO_PAGER: usize = usize::MAX;

/// Trap-layer error codes, returned in `rax`.
pub const ERR_INVALID_SYSCALL: isize = -1;
pub const ERR_INVALID_ARGUMENT: isize = -2;

/// Model errors are returned as `-(MODEL_ERROR_BASE + index)`.
pub const MODEL_ERROR_BASE: isize = 100;

/// `RetValueType` variants by the code the kernel's `error_index` gives them; codes 1, 9, 10, 11, 40 and 41 are unused.
const RET_VALUE_NAMES: [&str; 62] = [
    "SuccessUsize", "Unused", "SuccessPairUsize", "SuccessThreeUsize", "Success", "ErrorNoQuota",
    "ErrorVaInUse", "CpuIdle", "Error", "Unused", "Unused", "Unused", "ErrorContainerKilled",
    "ErrorContainerQuotaInsufficient", "ErrorProcessKilled", "ErrorThreadKilled", "ErrorNoPcid",
    "ErrorInvalidEndpoint", "ErrorIpcNoPeer", "ErrorIpcSameDirection", "ErrorIpcTypeMismatch",
    "ErrorIpcPeerKilled", "ErrorIpcSameProcess", "ErrorIpcSameContainer", "ErrorIpcCpuOwnerMismatch",
    "ErrorIpcCpuNotOff", "ErrorIpcPciOwnerMismatch", "ErrorPciOwnerMismatch", "ErrorPciNoIommuTable",
    "ErrorPciAlreadyAttached", "ErrorCpuOwnerMismatch", "ErrorCpuAlreadyOff", "ErrorCpuNotOff",
    "ErrorIpcSourceUnmapped", "ErrorIpcPageOwnerMismatch", "ErrorIpcEndpointSourceInvalid",
    "ErrorIpcEndpointTargetInUse", "ErrorIpcEndpointOwnerMismatch", "ErrorCallAcrossContainers",
    "ErrorReplyOutOfPhase", "Unused", "Unused", "ErrorContainerZombie",
    "ErrorIpcCalleeExited", "ErrorIpcCallerKilled", "ErrorInvalidChild", "ErrorIommuIovaAlreadyMapped",
    "ErrorIommuIovaNotMapped", "ErrorIommuVaNotMapped", "ErrorContainerLockOrderConflict", "ErrorIpcRangeNotUser",
    "ErrorIpcPciBarMapped", "ErrorIpcPciReceiverFull", "ErrorPciNotRootProcess", "ErrorPciAlreadyOwned", "ErrorPciFunctionArrayFull",
    "ErrorPciBarSlotInvalid", "ErrorPciBarNotMapped", "ErrorNoPager", "ErrorNoPageFaultCaller", "ResumeUnchanged", "EndThread",
];

/// Names the result in `rax`.
pub fn error_name(rax: isize) -> &'static str {
    match rax {
        r if r >= 0 => "Success",
        ERR_INVALID_SYSCALL => "InvalidSyscall",
        ERR_INVALID_ARGUMENT => "InvalidArgument",
        r => usize::try_from(-r - MODEL_ERROR_BASE).ok().and_then(|i| RET_VALUE_NAMES.get(i).copied()).unwrap_or("Unknown"),
    }
}

/// A syscall result: `rax` plus the optional second and third values.
#[derive(Debug, Clone, Copy)]
pub struct SysResult {
    pub rax: isize,
    pub rdx: usize,
    pub rsi: usize,
}

impl SysResult {
    pub fn is_ok(&self) -> bool {
        self.rax >= 0
    }
}

/// The eight-argument syscall: arguments six to eight travel in `r12`, `r13`, and `r14`, and the creation flags of the eight
/// thread-creating syscalls in `r15` (bit 0: the new thread uses floating point; 0 for every other syscall), all of which the
/// kernel restores on return. Naming the registers lets the compiler keep them for the call instead of moving values into them
/// by hand, which could overwrite an argument it had placed there.
pub unsafe fn syscall8(nr: usize, a: usize, b: usize, c: usize, d: usize, e: usize, f: usize, g: usize, h: usize, flags: usize) -> SysResult {
    let rax: isize;
    let rdx: usize;
    let rsi: usize;
    asm!(
        "syscall",
        inout("rax") nr => rax,
        inout("rdi") a => _,
        inout("rsi") b => rsi,
        inout("rdx") c => rdx,
        inout("r8") d => _,
        inout("r9") e => _,
        in("r12") f,
        in("r13") g,
        in("r14") h,
        in("r15") flags,
        out("rcx") _,
        out("r10") _,
        out("r11") _,
    );
    SysResult { rax, rdx, rsi }
}

pub unsafe fn syscall7(nr: usize, a: usize, b: usize, c: usize, d: usize, e: usize, f: usize, g: usize) -> SysResult {
    syscall8(nr, a, b, c, d, e, f, g, 0, 0)
}

pub unsafe fn syscall0(nr: usize) -> SysResult {
    syscall7(nr, 0, 0, 0, 0, 0, 0, 0)
}

pub unsafe fn syscall1(nr: usize, a: usize) -> SysResult {
    syscall7(nr, a, 0, 0, 0, 0, 0, 0)
}

pub unsafe fn syscall2(nr: usize, a: usize, b: usize) -> SysResult {
    syscall7(nr, a, b, 0, 0, 0, 0, 0)
}

pub unsafe fn syscall3(nr: usize, a: usize, b: usize, c: usize) -> SysResult {
    syscall7(nr, a, b, c, 0, 0, 0, 0)
}

pub unsafe fn syscall4(nr: usize, a: usize, b: usize, c: usize, d: usize) -> SysResult {
    syscall7(nr, a, b, c, d, 0, 0, 0)
}

pub unsafe fn syscall5(nr: usize, a: usize, b: usize, c: usize, d: usize, e: usize) -> SysResult {
    syscall7(nr, a, b, c, d, e, 0, 0)
}

// ---- trap-layer debug entries ----

pub unsafe fn sys_debug_print(data: *const u8, len: usize) -> isize {
    syscall2(NR_DEBUG_PRINT, data as usize, len).rax
}

/// Shuts down the machine (QEMU exits with `(code << 1) | 1`).
pub unsafe fn sys_debug_exit(code: usize) -> ! {
    syscall1(NR_DEBUG_EXIT, code);
    loop {}
}

// ---- verified entries ----

pub unsafe fn sys_alloc_quota_4k(alloc_amount: usize) -> isize {
    syscall1(NR_ALLOC_QUOTA_4K, alloc_amount).rax
}

/// Moves `alloc_amount` 4K quota from the calling process to the calling thread.
pub unsafe fn sys_alloc_thread_quota_4k(alloc_amount: usize) -> isize {
    syscall1(NR_ALLOC_THREAD_QUOTA_4K, alloc_amount).rax
}

pub unsafe fn sys_alloc_quota_2m(alloc_amount: usize) -> isize {
    syscall1(NR_ALLOC_QUOTA_2M, alloc_amount).rax
}

/// Moves `alloc_amount` 2M quota from the calling process to the calling thread.
pub unsafe fn sys_alloc_thread_quota_2m(alloc_amount: usize) -> isize {
    syscall1(NR_ALLOC_THREAD_QUOTA_2M, alloc_amount).rax
}

/// Moves `alloc_amount` 1G quota from the calling container to the calling process.
pub unsafe fn sys_alloc_quota_1g(alloc_amount: usize) -> isize {
    syscall1(NR_ALLOC_QUOTA_1G, alloc_amount).rax
}

/// Moves `alloc_amount` 1G quota from the calling process to the calling thread.
pub unsafe fn sys_alloc_thread_quota_1g(alloc_amount: usize) -> isize {
    syscall1(NR_ALLOC_THREAD_QUOTA_1G, alloc_amount).rax
}

/// Moves `return_amount` 4K quota from the calling process back to its container.
pub unsafe fn sys_return_quota_4k(return_amount: usize) -> isize {
    syscall1(NR_RETURN_QUOTA_4K, return_amount).rax
}

/// Moves `return_amount` 2M quota from the calling process back to its container.
pub unsafe fn sys_return_quota_2m(return_amount: usize) -> isize {
    syscall1(NR_RETURN_QUOTA_2M, return_amount).rax
}

/// Moves `return_amount` 1G quota from the calling process back to its container.
pub unsafe fn sys_return_quota_1g(return_amount: usize) -> isize {
    syscall1(NR_RETURN_QUOTA_1G, return_amount).rax
}

/// Moves `return_amount` 4K quota from the calling thread back to its process.
pub unsafe fn sys_return_thread_quota_4k(return_amount: usize) -> isize {
    syscall1(NR_RETURN_THREAD_QUOTA_4K, return_amount).rax
}

/// Moves `return_amount` 2M quota from the calling thread back to its process.
pub unsafe fn sys_return_thread_quota_2m(return_amount: usize) -> isize {
    syscall1(NR_RETURN_THREAD_QUOTA_2M, return_amount).rax
}

/// Moves `return_amount` 1G quota from the calling thread back to its process.
pub unsafe fn sys_return_thread_quota_1g(return_amount: usize) -> isize {
    syscall1(NR_RETURN_THREAD_QUOTA_1G, return_amount).rax
}

/// Merges up to `n` complete aligned 2M blocks in the calling container's free 4K pool and CPU caches.
/// Returns the actual block count, exchanging 512 thread 4K quota for one 2M quota per block.
pub unsafe fn sys_merge_2m(n: usize) -> isize {
    syscall1(NR_MERGE_2M, n).rax
}

/// Splits `n` free 2M blocks, exchanging one thread 2M quota for 512 thread 4K quota per block.
pub unsafe fn sys_split_2m(n: usize) -> isize {
    syscall1(NR_SPLIT_2M, n).rax
}

pub unsafe fn sys_schedule() -> isize {
    syscall0(NR_SCHEDULE).rax
}

pub unsafe fn sys_cpu_offline_request(target_cpu_id: usize) -> isize {
    syscall1(NR_CPU_OFFLINE_REQUEST, target_cpu_id).rax
}

pub unsafe fn sys_cpu_online(target_cpu_id: usize) -> isize {
    syscall1(NR_CPU_ONLINE, target_cpu_id).rax
}

/// Asks `target_cpu_id`, a cpu of the `child_idx`-th child of the caller's container, to go Off.
pub unsafe fn sys_cpu_offline_request_child(child_idx: usize, target_cpu_id: usize) -> isize {
    syscall2(NR_CPU_OFFLINE_REQUEST_CHILD, child_idx, target_cpu_id).rax
}

/// Brings `target_cpu_id`, an Off cpu of the `child_idx`-th child of the caller's container, back to Idle.
pub unsafe fn sys_cpu_online_child(child_idx: usize, target_cpu_id: usize) -> isize {
    syscall2(NR_CPU_ONLINE_CHILD, child_idx, target_cpu_id).rax
}

/// The creation flags of the eight thread-creating syscalls (`r15`): bit 0 when the new thread uses floating point.
fn creation_flags(uses_fp: bool) -> usize {
    uses_fp as usize
}

/// The new thread starts at `ip` with stack pointer `sp`, using floating point (x87, SSE, AVX, AVX-512) when `uses_fp`; a
/// thread created without it ends at its first floating-point or vector instruction. The other registers are copied from the
/// caller at the time of the call; a new floating-point thread's extended registers start in their initial configuration.
pub unsafe fn sys_new_thread(ip: usize, sp: usize, uses_fp: bool) -> isize {
    syscall8(NR_NEW_THREAD, ip, sp, 0, 0, 0, 0, 0, 0, creation_flags(uses_fp)).rax
}

pub unsafe fn sys_new_thread_with_endpoint(ep_idx: usize, ip: usize, sp: usize, uses_fp: bool) -> isize {
    syscall8(NR_NEW_THREAD_WITH_ENDPOINT, ep_idx, ip, sp, 0, 0, 0, 0, 0, creation_flags(uses_fp)).rax
}

/// Creates an empty receive endpoint of the caller's container at the caller's empty descriptor
/// `ep_idx`, funded by one 4K quota of the calling thread.
pub unsafe fn sys_new_endpoint(ep_idx: usize) -> isize {
    syscall1(NR_NEW_ENDPOINT, ep_idx).rax
}

/// Kills the `child`-th child of the calling process and its whole subtree: every thread is
/// reclaimed or left dangling for its callee, and every process is reclaimed.
/// Reclaimed quota owned by the caller's container returns to the calling process; use
/// `sys_alloc_thread_quota_*` to transfer it to a thread. Other owners retain their quota.
pub unsafe fn sys_kill_process(child: usize) -> isize {
    syscall1(NR_KILL_PROCESS, child).rax
}

/// Kills the `child`-th child container of the calling thread's container and every container below it:
/// their processes are killed, their cpus and free pages move to the calling container, and they are retired.
pub unsafe fn sys_kill_container(child: usize) -> isize {
    syscall1(NR_KILL_CONTAINER, child).rax
}

pub unsafe fn sys_mmap_4k(va: usize, range: usize) -> isize {
    syscall2(NR_MMAP_4K, va, range).rax
}

pub unsafe fn sys_unmap_4k(va: usize, range: usize) -> isize {
    syscall2(NR_UNMAP_4K, va, range).rax
}

/// Maps `range` fresh 2 MiB pages at the 2 MiB-aligned `va`, funded by the calling thread's 2M quota
/// (one per page) and 4K quota (for page tables).
pub unsafe fn sys_mmap_2m(va: usize, range: usize) -> isize {
    syscall2(NR_MMAP_2M, va, range).rax
}

/// Unmaps the `range` 2 MiB pages mapped at `va` and refunds their 2M quota to the container.
pub unsafe fn sys_unmap_2m(va: usize, range: usize) -> isize {
    syscall2(NR_UNMAP_2M, va, range).rax
}

/// Maps `range` fresh, zeroed 1 GiB pages at the 1 GiB-aligned `va`, funded by the calling thread's 1G quota
/// (one per page) and 4K quota (for page tables).
pub unsafe fn sys_mmap_1g(va: usize, range: usize) -> isize {
    syscall2(NR_MMAP_1G, va, range).rax
}

/// Unmaps the `range` 1 GiB pages mapped at `va` and refunds their 1G quota to the container.
pub unsafe fn sys_unmap_1g(va: usize, range: usize) -> isize {
    syscall2(NR_UNMAP_1G, va, range).rax
}

/// Maps the caller's `range` 4 KiB pages at `va` into its IOMMU table at `iova`.
pub unsafe fn sys_iommu_map_4k(va: usize, iova: usize, range: usize) -> isize {
    syscall3(NR_IOMMU_MAP_4K, va, iova, range).rax
}

/// Removes the caller's `range` 4 KiB IOMMU mappings at `iova`.
pub unsafe fn sys_iommu_unmap_4k(iova: usize, range: usize) -> isize {
    syscall2(NR_IOMMU_UNMAP_4K, iova, range).rax
}

/// The child's first thread uses floating point when `uses_fp`, as for `sys_new_thread`.
pub unsafe fn sys_new_process(va: usize, range: usize, ip: usize, sp: usize, uses_fp: bool) -> isize {
    syscall8(NR_NEW_PROCESS, va, range, ip, sp, 0, 0, 0, 0, creation_flags(uses_fp)).rax
}

/// Creates a live child using the caller process's PCID and shares its image range.
pub unsafe fn sys_new_process_share_pcid(va: usize, range: usize, ip: usize, sp: usize, uses_fp: bool) -> isize {
    syscall8(NR_NEW_PROCESS_SHARE_PCID, va, range, ip, sp, 0, 0, 0, 0, creation_flags(uses_fp)).rax
}

pub unsafe fn sys_new_process_with_endpoint(va: usize, range: usize, ep_idx: usize, ip: usize, sp: usize, uses_fp: bool) -> isize {
    syscall8(NR_NEW_PROCESS_WITH_ENDPOINT, va, range, ep_idx, ip, sp, 0, 0, 0, creation_flags(uses_fp)).rax
}

pub unsafe fn sys_new_process_with_iommu_and_endpoint(va: usize, range: usize, ep_idx: usize, ip: usize, sp: usize, uses_fp: bool) -> isize {
    syscall8(NR_NEW_PROCESS_WITH_IOMMU_AND_ENDPOINT, va, range, ep_idx, ip, sp, 0, 0, 0, creation_flags(uses_fp)).rax
}

/// Returns `(container, process, thread)` pointers on success. The root thread uses floating point when `uses_fp`.
pub unsafe fn sys_new_container(
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: usize, ip: usize, sp: usize, uses_fp: bool,
) -> SysResult {
    syscall8(NR_NEW_CONTAINER, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ip, sp, 0, creation_flags(uses_fp))
}

/// As `sys_new_container`; the root thread of the child holds, in descriptor 0, the caller's endpoint
/// `ep_idx`.
pub unsafe fn sys_new_container_with_endpoint(
    va: usize, range: usize, funding_page_count: usize, process_quota_4k: usize, transfer_cpu_id: usize, ep_idx: usize, ip: usize, sp: usize,
    uses_fp: bool,
) -> SysResult {
    syscall8(NR_NEW_CONTAINER_WITH_ENDPOINT, va, range, funding_page_count, process_quota_4k, transfer_cpu_id, ep_idx, ip, sp, creation_flags(uses_fp))
}

pub unsafe fn sys_send_empty(ep_idx: usize) -> isize {
    syscall1(NR_SEND_EMPTY, ep_idx).rax
}

pub unsafe fn sys_receive_empty(ep_idx: usize) -> isize {
    syscall1(NR_RECEIVE_EMPTY, ep_idx).rax
}

pub unsafe fn sys_send_empty_no_block(ep_idx: usize) -> isize {
    syscall1(NR_SEND_EMPTY_NO_BLOCK, ep_idx).rax
}

pub unsafe fn sys_receive_empty_no_block(ep_idx: usize) -> isize {
    syscall1(NR_RECEIVE_EMPTY_NO_BLOCK, ep_idx).rax
}

/// Calls the receive-call waiter at the head of `ep_idx` and returns its reply.
pub unsafe fn sys_call(ep_idx: usize) -> isize {
    syscall1(NR_CALL, ep_idx).rax
}

/// `sys_call` carrying `value`; the callee's `receive_call` or `reply_and_receive` returns it.
pub unsafe fn sys_call_usize(ep_idx: usize, value: usize) -> isize {
    syscall2(NR_CALL_USIZE, ep_idx, value).rax
}

/// Waits for a call on `ep_idx` and returns the caller's value, or 0 for a plain call.
pub unsafe fn sys_receive_call(ep_idx: usize) -> isize {
    syscall1(NR_RECEIVE_CALL, ep_idx).rax
}

/// Replies to the recorded caller, then waits for the next call on `ep_idx`.
pub unsafe fn sys_reply_and_receive(ep_idx: usize) -> isize {
    syscall1(NR_REPLY_AND_RECEIVE, ep_idx).rax
}

/// `sys_reply_and_receive` replying `value` to the caller.
pub unsafe fn sys_reply_and_receive_usize(ep_idx: usize, value: usize) -> isize {
    syscall2(NR_REPLY_AND_RECEIVE_USIZE, ep_idx, value).rax
}

/// Replies to the recorded caller, which resumes through the scheduler, and keeps running.
pub unsafe fn sys_reply() -> isize {
    syscall0(NR_REPLY).rax
}

/// `sys_reply` replying `value` to the caller.
pub unsafe fn sys_reply_usize(value: usize) -> isize {
    syscall1(NR_REPLY_USIZE, value).rax
}

/// Names descriptor `ep_idx` as the endpoint this thread's page faults are forwarded to as calls, or none with `NO_PAGER`.
pub unsafe fn sys_set_pager(ep_idx: usize) -> isize {
    syscall1(NR_SET_PAGER, ep_idx).rax
}

/// Maps the `range` 4K pages this thread's process maps at `va` also at `caller_va` in the process of the thread this thread is
/// answering, which must be blocked in a page fault forwarded to this thread. That thread pays its missing page tables: only when one is
/// missing must it hold three 4K quota per page. It stays blocked until this thread replies.
pub unsafe fn sys_share_caller_4k(va: usize, caller_va: usize, range: usize) -> isize {
    syscall3(NR_SHARE_CALLER_4K, va, caller_va, range).rax
}

/// Unmaps the `range` 4K pages mapped at `caller_va` in the process of the thread this thread is answering, which must be blocked in a
/// page fault forwarded to this thread; the quota of pages freed comes back to this thread (up to 4096) or to the container. The
/// answered thread stays blocked until this thread replies.
pub unsafe fn sys_unmap_caller_4k(caller_va: usize, range: usize) -> isize {
    syscall2(NR_UNMAP_CALLER_4K, caller_va, range).rax
}

/// The PCID of the process of the thread this thread is answering, which must be blocked in a page fault forwarded to this thread
/// from another process. No other live process of this container has it, except processes that `new_process_share_pcid` created
/// with that PCID or that created that process with it; a process created after that one ends may get it again. Changes nothing.
pub unsafe fn sys_caller_pcid() -> isize {
    syscall0(NR_CALLER_PCID).rax
}

pub unsafe fn sys_send_cpu(ep_idx: usize, transfer_cpu_id: usize) -> isize {
    syscall2(NR_SEND_CPU, ep_idx, transfer_cpu_id).rax
}

pub unsafe fn sys_receive_cpu(ep_idx: usize) -> isize {
    syscall1(NR_RECEIVE_CPU, ep_idx).rax
}

pub unsafe fn sys_send_pci(ep_idx: usize, bus: usize, dev: usize, fun: usize) -> isize {
    syscall4(NR_SEND_PCI, ep_idx, bus, dev, fun).rax
}

pub unsafe fn sys_receive_pci(ep_idx: usize, bus: usize, dev: usize, fun: usize) -> isize {
    syscall4(NR_RECEIVE_PCI, ep_idx, bus, dev, fun).rax
}

pub unsafe fn sys_send_endpoint(ep_idx: usize, source_ep_idx: usize) -> isize {
    syscall2(NR_SEND_ENDPOINT, ep_idx, source_ep_idx).rax
}

pub unsafe fn sys_receive_endpoint(ep_idx: usize, target_ep_idx: usize) -> isize {
    syscall2(NR_RECEIVE_ENDPOINT, ep_idx, target_ep_idx).rax
}

pub unsafe fn sys_send_pages(ep_idx: usize, va: usize, range: usize) -> isize {
    syscall3(NR_SEND_PAGES, ep_idx, va, range).rax
}

pub unsafe fn sys_receive_pages(ep_idx: usize, va: usize, range: usize) -> isize {
    syscall3(NR_RECEIVE_PAGES, ep_idx, va, range).rax
}

pub unsafe fn sys_debug_dma_device() -> isize {
    syscall0(NR_DEBUG_DMA_DEVICE).rax
}

pub unsafe fn sys_debug_dma_probe() -> isize {
    syscall1(NR_DEBUG_DMA_PROBE, 0).rax
}

/// Writes the eight bytes last read into EDU's device buffer to the fixed probe IOVA.
pub unsafe fn sys_debug_dma_write_probe() -> isize {
    syscall1(NR_DEBUG_DMA_PROBE, 1).rax
}

/// Looks up the loader's record of PCI function `bus:dev.fun`. Returns `(rax, rdx, rsi)`: `rax` is
/// `(class << 48) | (subclass << 40) | (vendor << 16) | device` for a recorded function, or
/// `ERR_INVALID_ARGUMENT` when it is not recorded; `rdx` is the BAR0 physical base and `rsi` its page
/// count (both 0 on error).
pub unsafe fn sys_pci_info(bus: usize, dev: usize, fun: usize) -> (isize, usize, usize) {
    let r = syscall3(NR_PCI_INFO, bus, dev, fun);
    (r.rax, r.rdx, r.rsi)
}

/// Reads BAR slot `i` of the loader's inventory (every assigned memory BAR, in B/D/F and BAR order). Returns
/// `(rax, rdx, rsi)`: `rax` is `(vendor << 40) | (device << 24) | (bdf << 8) | bar` and `rdx`, `rsi` the BAR's
/// physical base and size in bytes, or `rax` is `ERR_INVALID_ARGUMENT` past the last slot. Slot `i` is index `i` of the
/// kernel's BAR table, the `slot` of `sys_map_pci_bar_4k/2m`.
pub unsafe fn sys_pci_bar(i: usize) -> (isize, usize, usize) {
    let r = syscall1(NR_PCI_BAR, i);
    (r.rax, r.rdx, r.rsi)
}

/// Maps the 4K page `page_index` of BAR slot `slot` (counted from the slot's first page) at the 4K-aligned `va` as a
/// writable, non-executable, uncached IO leaf, when the caller's process owns the slot's function and nothing maps `va`;
/// directory pages are charged to the calling thread's 4K quota like `mmap_4k` (four 4K quota required).
pub unsafe fn sys_map_pci_bar_4k(slot: usize, page_index: usize, va: usize) -> isize {
    syscall3(NR_MAP_PCI_BAR_4K, slot, page_index, va).rax
}

/// Maps the 2M chunk `index` of BAR slot `slot` at the 2M-aligned `va` as a 2M IO leaf, when the whole chunk lies in the
/// slot, the caller's process owns the slot's function and nothing maps into the 2M window of `va` (two 4K quota required).
pub unsafe fn sys_map_pci_bar_2m(slot: usize, index: usize, va: usize) -> isize {
    syscall3(NR_MAP_PCI_BAR_2M, slot, index, va).rax
}

/// Removes the 4K IO leaf at `va`; `ErrorPciBarNotMapped` when `va` holds no 4K IO leaf (a RAM page included).
pub unsafe fn sys_unmap_pci_bar_4k(va: usize) -> isize {
    syscall1(NR_UNMAP_PCI_BAR_4K, va).rax
}

/// Removes the 2M IO leaf at `va`; `ErrorPciBarNotMapped` when `va` holds no 2M IO leaf.
pub unsafe fn sys_unmap_pci_bar_2m(va: usize) -> isize {
    syscall1(NR_UNMAP_PCI_BAR_2M, va).rax
}

pub unsafe fn sys_debug_null(force_iret: bool) -> isize {
    syscall1(NR_DEBUG_NULL, force_iret as usize).rax
}

pub unsafe fn sys_pci_attach_dma(bus: usize, dev: usize, fun: usize) -> isize {
    syscall3(NR_PCI_ATTACH_DMA, bus, dev, fun).rax
}

/// Claims the unowned PCI function `bus:dev.fun` for the calling process, which must be the root process of the root
/// container.
pub unsafe fn sys_pci_claim(bus: usize, dev: usize, fun: usize) -> isize {
    syscall3(NR_PCI_CLAIM, bus, dev, fun).rax
}
