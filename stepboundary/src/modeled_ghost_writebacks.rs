//! Actual payload calls inside an actor-owned KernelK writeback. The relation is carried
//! from the section entry, with the original payload preconditions on the borrowed value.

use veriflat_kernel_core::*;
use veriflat_kernel_core::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

pub proof fn ctn_mp_update_ghost_carries_holdings(
    section_start: KernelK, tracked krnl: &mut KernelK, key: RwLockContainerPtr, new_ghost: ContainerGhost, tracked lctx: &LocalContext,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).ctn_mp.perms_wf(),
        old(krnl).ctn_mp.dom().contains(key),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.ctn_mp.update_ghost(key, new_ghost);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub proof fn prc_mp_update_ghost_carries_holdings(
    section_start: KernelK, tracked krnl: &mut KernelK, key: RwLockProcessPtr, new_ghost: ProcessGhost, tracked lctx: &LocalContext,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).prc_mp.perms_wf(),
        old(krnl).prc_mp.dom().contains(key),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.prc_mp.update_ghost(key, new_ghost);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

pub proof fn thrd_mp_update_ghost_carries_holdings(
    section_start: KernelK, tracked krnl: &mut KernelK, key: RwLockThreadPtr, new_ghost: ThreadGhost, tracked lctx: &LocalContext,
)
    requires
        other_threads_holdings_kept(section_start, *old(krnl), lctx.thread_id()),
        old(krnl).thrd_mp.perms_wf(),
        old(krnl).thrd_mp.dom().contains(key),
    ensures
        other_threads_holdings_kept(section_start, *final(krnl), lctx.thread_id()),
{
    krnl.thrd_mp.update_ghost(key, new_ghost);
    assert(other_threads_holdings_kept(section_start, *krnl, lctx.thread_id())) by {
        reveal(other_threads_holdings_kept);
    };
}

}
