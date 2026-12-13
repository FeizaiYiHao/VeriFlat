use vstd::prelude::*;
use crate::{define::*};

verus! {
pub tracked enum LockState {
    ReadLock,
    WriteLock,
}

/// Opaque identity of one acquisition of a lock.
pub type LockToken = usize;

/// Permission of one held lock: `token()` matches the token its `LockCell` records for the holder `thread_id()`, and
/// `lock_id()` is the ordering id entered in the typed held-lock maps at acquisition.
pub tracked struct LockPerm {
    local_thread_id: LockThreadId,
    lock_id: LockToken,
    ordering_lock_id: LockId,
    state: LockState,
}

impl LockPerm {
    pub closed spec fn token(&self) -> LockToken { self.lock_id }
    pub closed spec fn lock_id(&self) -> LockId { self.ordering_lock_id }
    pub closed spec fn thread_id(&self) -> LockThreadId { self.local_thread_id }
    pub closed spec fn state(&self) -> LockState { self.state }
}
}
