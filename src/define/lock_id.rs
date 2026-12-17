use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::*;
use core::cmp::Ordering;

use crate::define::*;
use crate::pagetable_concurrent::WindowVa;
verus! {
// -------------------- Begin of const ------------------------
// A being-killed object (any kill-state type) reports the minimal id (Min, Min, KILLED_LOCK_MAJOR,
// minor): the killer keeps it held across sections and may still acquire every ordinary lock afterwards.
pub const KILLED_LOCK_MAJOR: LockMajorId = 0;
pub const CPU_LOCK_MAJOR_RUNNING: LockMajorId = 1;
pub const CPU_LOCK_MAJOR_IDLE: LockMajorId = 2;
// An Off cpu's lock sorts after every other kind of lock, so it is taken last, and only while the owning cpu-set lock
// shows the cpu among the set's off members.
pub const CPU_LOCK_MAJOR_OFF: LockMajorId = 30002;
pub const PCID_NEEDFLUSH_LOCK_MAJOR: LockMajorId = 30001;
pub const CONTAINER_LOCK_MAJOR: LockMajorId = 101;
// Per-container offline request cells have the fixed owner (Some(C.depth), None). cpu_offline_check probes and
// releases a cell, then reacquires it after C's process and thread locks and before CS(C).
pub const CPU_OFFLINE_FLAG_LOCK_MAJOR: LockMajorId = 104;
pub const PROCESS_LOCK_MAJOR: LockMajorId = 105;
pub const THREAD_LOCK_MAJOR: LockMajorId = 106;
// A KILLED thread stays write-held across sections; its id sits above the killer's own thread and below every ownerless
// lock, so the holder can still reclaim its page and allocator slots afterwards. `+ 2` keeps the value 108 that SystemCalls.md
// cites; major 107 is unused.
pub const THREAD_KILLED_LOCK_MAJOR: LockMajorId = THREAD_LOCK_MAJOR + 2;

pub const ALLOCATED_PAGE_MAJOR: LockMajorId = 1000;
// Owned pages (Owned4k, Owned2m, Owned1g) are never write-locked: they are retyped immediately. Give them a very low
// major so they don't interfere with real lock ordering.
pub const OWNED_PAGE_LOCK_MAJOR: LockMajorId = 1;

// A thread waiting for a reply orders below a dangling (dead) thread, and both below the allocated pages and the endpoints: a killer
// that holds a waiting victim can lock its dead caller, free that caller's page, and drop the victim's endpoint descriptors. The
// call-depth rank in the minor orders two waiting threads.
pub const THREAD_REPLY_WAITING_LOCK_MAJOR: LockMajorId = 997;
pub const THREAD_DANGLING_LOCK_MAJOR: LockMajorId = 998;
pub const THREAD_IPC_TRANSIT_LOCK_MAJOR: LockMajorId = 10000;
pub const ENDPOINT_LOCK_MAJOR: LockMajorId = 10001;
// The page of an endpoint follows the endpoint lock, so the holder of an endpoint's last reference can lock its page
// to release it. Allocator caches and quotas still follow.
pub const ENDPOINT_PAGE_MAJOR: LockMajorId = ENDPOINT_LOCK_MAJOR + 1;
pub const THREAD_BLOCKED_LOCK_MAJOR: LockMajorId = ENDPOINT_PAGE_MAJOR + 1;
// A rendezvous discovers and pins its blocked peer before it can discover the
// two process address spaces.  Page tables therefore follow blocked threads;
// mapped pages still follow both page-table kinds.
pub const PAGE_TABLE_LOCK_MAJOR: LockMajorId = THREAD_BLOCKED_LOCK_MAJOR + 1;
// The one static VT-d root table precedes the IOMMU tables: an exiting process detaches its functions under the root
// table and write-locks its own IOMMU table before it releases the root table.
pub const IOMMU_ROOT_TABLE_LOCK_MAJOR: LockMajorId = PAGE_TABLE_LOCK_MAJOR + 1;
pub const IOMMU_TABLE_LOCK_MAJOR: LockMajorId = IOMMU_ROOT_TABLE_LOCK_MAJOR + 1;
// Page-table 2M window locks sit above every page-table and IOMMU table lock and below every page lock.
pub const PAGE_TABLE_WINDOW_LOCK_MAJOR: LockMajorId = IOMMU_TABLE_LOCK_MAJOR + 1;
// A table's walk pages follow both table kinds, so the holder of a table can lock the walk pages it unlinks.
pub const PAGETABLE_PAGE_MAJOR: LockMajorId = PAGE_TABLE_WINDOW_LOCK_MAJOR + 1;
pub const MAPPED_PAGE_LOCK_MAJOR: LockMajorId = PAGETABLE_PAGE_MAJOR + 1;

// CPU sets are discovered through IPC peers; their locks follow mapped pages.
pub const CPU_SET_LOCK_MAJOR: LockMajorId = MAPPED_PAGE_LOCK_MAJOR + 1;

// An endpoint rendezvous discovers the peer only after locking the endpoint
// and that blocked thread. Its owning-container scheduler is therefore locked
// afterward. Keep allocation above the scheduler so new-thread creation can
// still allocate while holding the destination scheduler.
pub const SCHEDULER_LOCK_MAJOR: LockMajorId = CPU_SET_LOCK_MAJOR + 1;
// Allocator caches, pools, and quotas split their majors by page size (4K < 2M < 1G) so one section can hold
// the same-kind objects of several sizes; same-size objects of two containers are ordered by the minor.
pub const ALLOCATOR_SIZE_4K: usize = 0;
pub const ALLOCATOR_SIZE_2M: usize = 1;
pub const ALLOCATOR_SIZE_1G: usize = 2;
pub const ALLOCATOR_CACHE_4K_MAJOR: LockMajorId = SCHEDULER_LOCK_MAJOR + 1;
pub const ALLOCATOR_CACHE_2M_MAJOR: LockMajorId = ALLOCATOR_CACHE_4K_MAJOR + 1;
pub const ALLOCATOR_CACHE_1G_MAJOR: LockMajorId = ALLOCATOR_CACHE_2M_MAJOR + 1;
pub const ALLOCATOR_GLOBAL_POOL_4K_MAJOR: LockMajorId = ALLOCATOR_CACHE_1G_MAJOR + 1;
pub const ALLOCATOR_GLOBAL_POOL_2M_MAJOR: LockMajorId = ALLOCATOR_GLOBAL_POOL_4K_MAJOR + 1;
pub const ALLOCATOR_GLOBAL_POOL_1G_MAJOR: LockMajorId = ALLOCATOR_GLOBAL_POOL_2M_MAJOR + 1;
pub const THREAD_SCHEDULED_LOCK_MAJOR: LockMajorId = 20001;

pub const FREE_PAGE_LOCK_MAJOR: LockMajorId = 30000;
pub const MERGED_PAGE_LOCK_MAJOR: LockMajorId = 30000;

pub const QUOTA_4K_MAJOR: LockMajorId = THREAD_SCHEDULED_LOCK_MAJOR + 1;
pub const QUOTA_2M_MAJOR: LockMajorId = QUOTA_4K_MAJOR + 1;
pub const QUOTA_1G_MAJOR: LockMajorId = QUOTA_2M_MAJOR + 1;
// The PCID counter cells and then the ownerless PCID allocator follow every quota: new_process claims after its windows, an
// exiting last thread after its 4K quota, a retiring container after its quotas. Only needflush, free pages and off cpus
// follow. The counter minor is its PCID.
pub const PCID_COUNTER_LOCK_MAJOR: LockMajorId = QUOTA_1G_MAJOR + 1;
pub const PCID_ALLOCATOR_LOCK_MAJOR: LockMajorId = QUOTA_1G_MAJOR + 2;

pub open spec fn allocator_cache_major(size: usize) -> LockMajorId {
    if size == ALLOCATOR_SIZE_4K { ALLOCATOR_CACHE_4K_MAJOR } else if size == ALLOCATOR_SIZE_2M { ALLOCATOR_CACHE_2M_MAJOR } else { ALLOCATOR_CACHE_1G_MAJOR }
}

pub open spec fn allocator_global_pool_major(size: usize) -> LockMajorId {
    if size == ALLOCATOR_SIZE_4K { ALLOCATOR_GLOBAL_POOL_4K_MAJOR } else if size == ALLOCATOR_SIZE_2M { ALLOCATOR_GLOBAL_POOL_2M_MAJOR } else { ALLOCATOR_GLOBAL_POOL_1G_MAJOR }
}

pub open spec fn allocator_quota_major(size: usize) -> LockMajorId {
    if size == ALLOCATOR_SIZE_4K { QUOTA_4K_MAJOR } else if size == ALLOCATOR_SIZE_2M { QUOTA_2M_MAJOR } else { QUOTA_1G_MAJOR }
}
// -------------------- End of const --------------------------

// -------------------- Begin of lock thread id  --------------
/// A lock is held by the kernel execution of one cpu, so the holder id is the cpu id.
pub type LockThreadId = CpuId;
// -------------------- End of lock thread id  ----------------

// -------------------- Begin of lock id  ---------------------
#[derive(PartialEq, Eq, Clone, Copy)]
pub enum LockOwnerId {
    Min,
    Some(usize),
    None,
}
impl LockOwnerId {
    pub open spec fn none() -> Self { LockOwnerId::None }
    pub open spec fn spec_gt(self, other: Self) -> bool {
        // Owner-id order (low → high): Min < Some(small) < … < Some(big) < None.
        //   - `Min` sorts lowest: a killed object sinks below every live owner, so its killer may still acquire every
        //     ordinary lock afterwards.
        //   - `None` sorts highest: an object without a concrete owner is locked after every owned object of a section.
        match (self, other) {
            (LockOwnerId::Some(x), LockOwnerId::Some(y)) => x > y,
            (LockOwnerId::Some(_), LockOwnerId::Min) => true,
            (LockOwnerId::None, LockOwnerId::Min) => true,
            (LockOwnerId::None, LockOwnerId::Some(_)) => true,
            _ => false,
        }
    }
    pub open spec fn spec_ge(self, other: Self) -> bool {
        ||| self == other
        ||| self > other
    }
    /// Mirror of `spec_gt`: `a < b` iff `b > a`.
    pub open spec fn spec_lt(self, other: Self) -> bool {
        match (self, other) {
            (LockOwnerId::Some(x), LockOwnerId::Some(y)) => x < y,
            (LockOwnerId::Min, LockOwnerId::Some(_)) => true,
            (LockOwnerId::Min, LockOwnerId::None) => true,
            (LockOwnerId::Some(_), LockOwnerId::None) => true,
            _ => false,
        }
    }
    pub open spec fn spec_le(self, other: Self) -> bool {
        ||| self == other
        ||| self < other
    }
}

/// Exec mirror of `spec_lt`, used by the dynamic container acquire to decide a depth conflict.
pub fn lock_owner_lt(lhs: LockOwnerId, rhs: LockOwnerId) -> (ret: bool)
    ensures
        ret == (lhs < rhs),
{
    match (lhs, rhs) {
        (LockOwnerId::Min, LockOwnerId::Min) => false,
        (LockOwnerId::Min, _) => true,
        (LockOwnerId::Some(x), LockOwnerId::Some(y)) => x < y,
        (LockOwnerId::Some(_), LockOwnerId::None) => true,
        _ => false,
    }
}

/// Where one owner component of a lock family's ordering id comes from: the payload's own owner id, a fixed id of the
/// read-only data, or the concrete owner recorded by the current dynamic write acquisition.
pub ghost enum OwnerSource {
    Payload,
    Fixed(LockOwnerId),
    Dynamic,
}

pub type LockMajorId = usize;
// Minor ids compare lexicographically, front to back; a strict prefix sorts before every extension.
pub type LockMinorId = Seq<usize>;

// The one-element branch repeats the recursive case so singleton minors compare without a second unfolding.
pub open spec fn lock_minor_lt(lhs: LockMinorId, rhs: LockMinorId) -> bool
    decreases lhs.len(),
{
    if lhs.len() == 0 { rhs.len() > 0 }
    else if rhs.len() == 0 { false }
    else if lhs[0] != rhs[0] { lhs[0] < rhs[0] }
    else if lhs.len() == 1 { rhs.len() > 1 }
    else { lock_minor_lt(lhs.skip(1), rhs.skip(1)) }
}
pub struct LockId {
    pub ctn_owner: LockOwnerId,
    pub prc_owner: LockOwnerId,
    pub major: LockMajorId,
    pub minor: LockMinorId,
}

pub proof fn lock_id_fields_eq_implies_eq()
    ensures
        forall|lock_id1: LockId, lock_id2: LockId| {
            &&& lock_id1.ctn_owner == lock_id2.ctn_owner
            &&& lock_id1.prc_owner == lock_id2.prc_owner
            &&& lock_id1.major == lock_id2.major
            &&& lock_id1.minor == lock_id2.minor
        } ==> lock_id1 == lock_id2
{}

impl LockId {
    pub open spec fn spec_gt(self, other: Self) -> bool {
        if self.ctn_owner != other.ctn_owner { self.ctn_owner > other.ctn_owner }
        else if self.prc_owner != other.prc_owner { self.prc_owner > other.prc_owner }
        else if self.major != other.major { self.major > other.major }
        else { lock_minor_lt(other.minor, self.minor) }
    }
    pub open spec fn spec_ge(self, other: Self) -> bool {
        ||| self == other
        ||| self > other
    }
    pub open spec fn spec_lt(self, other: Self) -> bool {
        if self.ctn_owner != other.ctn_owner { self.ctn_owner < other.ctn_owner }
        else if self.prc_owner != other.prc_owner { self.prc_owner < other.prc_owner }
        else if self.major != other.major { self.major < other.major }
        else { lock_minor_lt(self.minor, other.minor) }
    }
    pub open spec fn spec_le(self, other: Self) -> bool {
        ||| self == other
        ||| self < other
    }
}

/// Ordering id of a container write-acquired dynamically for the concrete process owner `write_owner`.
pub open spec fn dynamic_container_lock_id(ctn_ptr: RwLockContainerPtr, container_depth: usize, write_owner: LockOwnerId) -> LockId {
    LockId { ctn_owner: LockOwnerId::Some(container_depth), prc_owner: write_owner, major: CONTAINER_LOCK_MAJOR, minor: seq![ctn_ptr] }
}

// -------------------- End of lock id  -----------------------

// -------------------- Begin of kernel obj id ----------------
//
// Ghost identifier of a lockable kernel object. Each variant carries enough
// information to uniquely locate the object in the kernel. It is paired with
// the dynamic `LockId` in the `LocalContext` typed held-lock maps.
//
// The caller passes a `Ghost<KernelObjId>` to every lock call. The lock primitive does not check that `obj_id` names the
// physical object: the lock id, which the lock traits tie to the object, carries soundness. The caller proves at each
// acquire that `obj_id` is not yet in the held-lock maps, and `typed_lock_maps_aligned` relates each held-lock map entry
// to the physical lock.
pub ghost enum KernelObjId {
    Container(RwLockContainerPtr),
    Process(RwLockProcessPtr),
    Thread(RwLockThreadPtr),
    Endpoint(RwLockEndpointPtr),
    SchedulerShard(RwLockSchedulerPtr, CpuId),
    PcidAllocator(RwLockPcidAllocatorPtr),
    CpuSet(RwLockCpuSetPtr),
    PageTable(RwLockPageTableRoot),
    // One 2M window of a page table: the L2 entry word of the window is its spin lock.
    PageTableWindow(RwLockPageTableRoot, WindowVa),
    IommuTable(RwLockPageTableRoot),
    IommuRootTable(PAddr),
    Page(PageIndex),
    Cpu(CpuId),
    PcidNeedFlush(CpuId, Pcid),
    CpuOfflineFlag(RwLockCpuOfflineFlagsPtr, CpuId),
    PcidCounter(RwLockPcidCountersPtr, Pcid),
    AllocatorQuota(PageSize, RwLockPageAllocatorPtr),
    AllocatorCache(PageSize, RwLockPageAllocatorPtr, CpuId),
    AllocatorGlobalPool(PageSize, RwLockPageAllocatorPtr),
}

// -------------------- End of kernel obj id ------------------
}
