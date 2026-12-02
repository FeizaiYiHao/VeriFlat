//! Transitivity of the holding relation across two steps by the same kernel actor.
use crate::*;
use crate::kernel::step_boundary_holdings::*;
use vstd::prelude::*;

verus! {

/// The intermediate table hold keeps the same owning process present across both transitions.
// Keep each proved family opaque while composing the nine results.
enum HoldingFamily {
    CpuOperations,
    ProcessObjects,
    TableRoots,
    CpuAndPageSlots,
    SchedulerAndOffline,
    Allocator4K,
    Allocator2M,
    Allocator1G,
    TableOwnersAndWindows,
}

#[verifier::opaque]
spec fn family_holdings_kept(family: HoldingFamily, pre: KernelK, post: KernelK, actor: LockThreadId) -> bool {
    match family {
        HoldingFamily::CpuOperations => cpu_operations_kept(pre, post, actor),
        HoldingFamily::ProcessObjects => process_objects_kept(pre, post, actor),
        HoldingFamily::TableRoots => table_roots_kept(pre, post, actor),
        HoldingFamily::CpuAndPageSlots => cpu_and_page_slots_kept(pre, post, actor),
        HoldingFamily::SchedulerAndOffline => scheduler_and_offline_kept(pre, post, actor),
        HoldingFamily::Allocator4K => allocator_4k_kept(pre, post, actor),
        HoldingFamily::Allocator2M => allocator_2m_kept(pre, post, actor),
        HoldingFamily::Allocator1G => allocator_1g_kept(pre, post, actor),
        HoldingFamily::TableOwnersAndWindows => table_owners_and_windows_kept(pre, post, actor),
    }
}

proof fn consecutive_holdings_kept_implies_process_objects_kept(first: KernelK, middle: KernelK, last: KernelK, actor: LockThreadId)
    requires
        family_holdings_kept(HoldingFamily::ProcessObjects, first, middle, actor),
        family_holdings_kept(HoldingFamily::ProcessObjects, middle, last, actor),
    ensures family_holdings_kept(HoldingFamily::ProcessObjects, first, last, actor),
{
    hide(holder_lock_tokens);
    reveal(family_holdings_kept);
}

proof fn consecutive_holdings_kept_implies_cpu_and_page_slots_kept(first: KernelK, middle: KernelK, last: KernelK, actor: LockThreadId)
    requires
        family_holdings_kept(HoldingFamily::CpuAndPageSlots, first, middle, actor),
        family_holdings_kept(HoldingFamily::CpuAndPageSlots, middle, last, actor),
    ensures family_holdings_kept(HoldingFamily::CpuAndPageSlots, first, last, actor),
{
    hide(holder_lock_tokens);
    reveal(family_holdings_kept);
}

proof fn consecutive_holdings_kept_implies_allocator_1g_kept(first: KernelK, middle: KernelK, last: KernelK, actor: LockThreadId)
    requires
        family_holdings_kept(HoldingFamily::Allocator1G, first, middle, actor),
        family_holdings_kept(HoldingFamily::Allocator1G, middle, last, actor),
    ensures family_holdings_kept(HoldingFamily::Allocator1G, first, last, actor),
{
    hide(holder_lock_tokens);
    reveal(family_holdings_kept);
}

proof fn holdings_kept_implies_family_relations(pre: KernelK, post: KernelK, actor: LockThreadId)
    requires other_threads_holdings_kept(pre, post, actor),
    ensures
        family_holdings_kept(HoldingFamily::CpuOperations, pre, post, actor),
        family_holdings_kept(HoldingFamily::ProcessObjects, pre, post, actor),
        family_holdings_kept(HoldingFamily::TableRoots, pre, post, actor),
        family_holdings_kept(HoldingFamily::CpuAndPageSlots, pre, post, actor),
        family_holdings_kept(HoldingFamily::SchedulerAndOffline, pre, post, actor),
        family_holdings_kept(HoldingFamily::Allocator4K, pre, post, actor),
        family_holdings_kept(HoldingFamily::Allocator2M, pre, post, actor),
        family_holdings_kept(HoldingFamily::Allocator1G, pre, post, actor),
        family_holdings_kept(HoldingFamily::TableOwnersAndWindows, pre, post, actor),
{
    reveal(family_holdings_kept);
    reveal(other_threads_holdings_kept);
}

proof fn family_relations_imply_holdings_kept(pre: KernelK, post: KernelK, actor: LockThreadId)
    requires
        family_holdings_kept(HoldingFamily::CpuOperations, pre, post, actor),
        family_holdings_kept(HoldingFamily::ProcessObjects, pre, post, actor),
        family_holdings_kept(HoldingFamily::TableRoots, pre, post, actor),
        family_holdings_kept(HoldingFamily::CpuAndPageSlots, pre, post, actor),
        family_holdings_kept(HoldingFamily::SchedulerAndOffline, pre, post, actor),
        family_holdings_kept(HoldingFamily::Allocator4K, pre, post, actor),
        family_holdings_kept(HoldingFamily::Allocator2M, pre, post, actor),
        family_holdings_kept(HoldingFamily::Allocator1G, pre, post, actor),
        family_holdings_kept(HoldingFamily::TableOwnersAndWindows, pre, post, actor),
    ensures other_threads_holdings_kept(pre, post, actor),
{
    reveal(family_holdings_kept);
    reveal(other_threads_holdings_kept);
}

/// Compose two kernel transitions by the same actor.
pub broadcast proof fn consecutive_other_threads_holdings_kept_implies_other_threads_holdings_kept(
    first: KernelK, middle: KernelK, last: KernelK, actor: LockThreadId,
)
    requires
        #[trigger] other_threads_holdings_kept(first, middle, actor),
        #[trigger] other_threads_holdings_kept(middle, last, actor),
    ensures other_threads_holdings_kept(first, last, actor),
{
    assert(other_threads_holdings_kept(first, last, actor)) by {
        holdings_kept_implies_family_relations(first, middle, actor);
        holdings_kept_implies_family_relations(middle, last, actor);
        assert(family_holdings_kept(HoldingFamily::CpuOperations, first, last, actor)) by {
            reveal(family_holdings_kept);
        };
        consecutive_holdings_kept_implies_process_objects_kept(first, middle, last, actor);
        assert(family_holdings_kept(HoldingFamily::TableRoots, first, last, actor)) by {
            reveal(family_holdings_kept);
        };
        consecutive_holdings_kept_implies_cpu_and_page_slots_kept(first, middle, last, actor);
        assert(family_holdings_kept(HoldingFamily::SchedulerAndOffline, first, last, actor)) by {
            reveal(family_holdings_kept);
        };
        assert(family_holdings_kept(HoldingFamily::Allocator4K, first, last, actor)) by {
            reveal(family_holdings_kept);
        };
        assert(family_holdings_kept(HoldingFamily::Allocator2M, first, last, actor)) by {
            reveal(family_holdings_kept);
        };
        consecutive_holdings_kept_implies_allocator_1g_kept(first, middle, last, actor);
        assert(family_holdings_kept(HoldingFamily::TableOwnersAndWindows, first, last, actor)) by {
            reveal(family_holdings_kept);
        };
        family_relations_imply_holdings_kept(first, last, actor);
    };
}



}
