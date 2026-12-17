use vstd::prelude::*;
use crate::*;

verus! {
impl Thread {
    pub open spec fn free_quota_pending_4k_at_depth(&self, depth: usize) -> usize
        recommends
            self.inv(),
            depth <= self.ctn_depth,
    {
        if depth == self.ctn_depth { self.direct_free_quota_pending_4k.view() }
        else { self.indirect_free_quota_pending_4k.view().spec_index(depth as int) }
    }

    pub fn add_free_quota_pending_4k(&mut self, depth: usize, counter: &mut usize)
        requires
            old(self).inv(),
            depth <= old(self).ctn_depth,
            *old(counter) == old(self).free_quota_pending_4k_at_depth(depth),
            *old(counter) < usize::MAX,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == *old(counter) + 1,
            *final(counter) == final(self).free_quota_pending_4k_at_depth(depth),
            final(self).direct_free_quota_pending_4k.view() == old(self).direct_free_quota_pending_4k.view() + if depth == old(self).ctn_depth { 1int } else { 0int },
            final(self).indirect_free_quota_pending_4k.view()
                == if depth < old(self).ctn_depth { old(self).indirect_free_quota_pending_4k.view().update(depth as int, *final(counter)) } else { old(self).indirect_free_quota_pending_4k.view() },
            *final(self) == (Thread { direct_free_quota_pending_4k: final(self).direct_free_quota_pending_4k, indirect_free_quota_pending_4k: final(self).indirect_free_quota_pending_4k, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        *counter = *counter + 1;
        if depth == self.ctn_depth {
            self.direct_free_quota_pending_4k = Ghost(*counter);
        } else {
            self.indirect_free_quota_pending_4k = Ghost(self.indirect_free_quota_pending_4k.view().update(depth as int, *counter));
        }
    }

    pub fn clear_free_quota_pending_4k(&mut self, depth: usize, counter: &mut usize)
        requires
            old(self).inv(),
            depth <= old(self).ctn_depth,
            *old(counter) == old(self).free_quota_pending_4k_at_depth(depth),
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == 0,
            final(self).free_quota_pending_4k_at_depth(depth) == 0,
            final(self).direct_free_quota_pending_4k.view() == if depth == old(self).ctn_depth { 0usize } else { old(self).direct_free_quota_pending_4k.view() },
            final(self).indirect_free_quota_pending_4k.view() == if depth < old(self).ctn_depth { old(self).indirect_free_quota_pending_4k.view().update(depth as int, 0usize) } else { old(self).indirect_free_quota_pending_4k.view() },
            *final(self) == (Thread { direct_free_quota_pending_4k: final(self).direct_free_quota_pending_4k, indirect_free_quota_pending_4k: final(self).indirect_free_quota_pending_4k, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        *counter = 0;
        if depth == self.ctn_depth {
            self.direct_free_quota_pending_4k = Ghost(0usize);
        } else {
            self.indirect_free_quota_pending_4k = Ghost(self.indirect_free_quota_pending_4k.view().update(depth as int, 0usize));
        }
    }

    /// Moves the direct pending 4K quota `counter` into this thread's 4K quota.
    pub fn refund_direct_free_quota_pending_4k(&mut self, counter: &mut usize)
        requires
            old(self).inv(),
            !(old(self).state is DANGLING),
            *old(counter) == old(self).direct_free_quota_pending_4k.view(),
            old(self).quota_4k + *old(counter) <= usize::MAX,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == 0,
            final(self).quota_4k == old(self).quota_4k + *old(counter),
            final(self).direct_free_quota_pending_4k.view() == 0,
            *final(self) == (Thread { quota_4k: final(self).quota_4k, direct_free_quota_pending_4k: final(self).direct_free_quota_pending_4k, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.quota_4k = self.quota_4k + *counter;
        self.direct_free_quota_pending_4k = Ghost(0usize);
        *counter = 0;
    }

    pub open spec fn free_quota_pending_2m_at_depth(&self, depth: usize) -> usize
        recommends
            self.inv(),
            depth <= self.ctn_depth,
    {
        if depth == self.ctn_depth { self.direct_free_quota_pending_2m.view() }
        else { self.indirect_free_quota_pending_2m.view().spec_index(depth as int) }
    }

    pub fn add_free_quota_pending_2m(&mut self, depth: usize, counter: &mut usize)
        requires
            old(self).inv(),
            depth <= old(self).ctn_depth,
            *old(counter) == old(self).free_quota_pending_2m_at_depth(depth),
            *old(counter) < usize::MAX,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == *old(counter) + 1,
            *final(counter) == final(self).free_quota_pending_2m_at_depth(depth),
            final(self).direct_free_quota_pending_2m.view() == old(self).direct_free_quota_pending_2m.view() + if depth == old(self).ctn_depth { 1int } else { 0int },
            final(self).indirect_free_quota_pending_2m.view()
                == if depth < old(self).ctn_depth { old(self).indirect_free_quota_pending_2m.view().update(depth as int, *final(counter)) } else { old(self).indirect_free_quota_pending_2m.view() },
            *final(self) == (Thread { direct_free_quota_pending_2m: final(self).direct_free_quota_pending_2m, indirect_free_quota_pending_2m: final(self).indirect_free_quota_pending_2m, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        *counter = *counter + 1;
        if depth == self.ctn_depth {
            self.direct_free_quota_pending_2m = Ghost(*counter);
        } else {
            self.indirect_free_quota_pending_2m = Ghost(self.indirect_free_quota_pending_2m.view().update(depth as int, *counter));
        }
    }

    pub fn clear_free_quota_pending_2m(&mut self, depth: usize, counter: &mut usize)
        requires
            old(self).inv(),
            depth <= old(self).ctn_depth,
            *old(counter) == old(self).free_quota_pending_2m_at_depth(depth),
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == 0,
            final(self).free_quota_pending_2m_at_depth(depth) == 0,
            final(self).direct_free_quota_pending_2m.view() == if depth == old(self).ctn_depth { 0usize } else { old(self).direct_free_quota_pending_2m.view() },
            final(self).indirect_free_quota_pending_2m.view() == if depth < old(self).ctn_depth { old(self).indirect_free_quota_pending_2m.view().update(depth as int, 0usize) } else { old(self).indirect_free_quota_pending_2m.view() },
            *final(self) == (Thread { direct_free_quota_pending_2m: final(self).direct_free_quota_pending_2m, indirect_free_quota_pending_2m: final(self).indirect_free_quota_pending_2m, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        *counter = 0;
        if depth == self.ctn_depth {
            self.direct_free_quota_pending_2m = Ghost(0usize);
        } else {
            self.indirect_free_quota_pending_2m = Ghost(self.indirect_free_quota_pending_2m.view().update(depth as int, 0usize));
        }
    }

    /// Moves the direct pending 2M quota `counter` into this thread's 2M quota.
    pub fn refund_direct_free_quota_pending_2m(&mut self, counter: &mut usize)
        requires
            old(self).inv(),
            !(old(self).state is DANGLING),
            *old(counter) == old(self).direct_free_quota_pending_2m.view(),
            old(self).quota_2m + *old(counter) <= usize::MAX,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == 0,
            final(self).quota_2m == old(self).quota_2m + *old(counter),
            final(self).direct_free_quota_pending_2m.view() == 0,
            *final(self) == (Thread { quota_2m: final(self).quota_2m, direct_free_quota_pending_2m: final(self).direct_free_quota_pending_2m, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.quota_2m = self.quota_2m + *counter;
        self.direct_free_quota_pending_2m = Ghost(0usize);
        *counter = 0;
    }

    pub open spec fn free_quota_pending_1g_at_depth(&self, depth: usize) -> usize
        recommends
            self.inv(),
            depth <= self.ctn_depth,
    {
        if depth == self.ctn_depth { self.direct_free_quota_pending_1g.view() }
        else { self.indirect_free_quota_pending_1g.view().spec_index(depth as int) }
    }

    pub fn add_free_quota_pending_1g(&mut self, depth: usize, counter: &mut usize)
        requires
            old(self).inv(),
            depth <= old(self).ctn_depth,
            *old(counter) == old(self).free_quota_pending_1g_at_depth(depth),
            *old(counter) < usize::MAX,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == *old(counter) + 1,
            *final(counter) == final(self).free_quota_pending_1g_at_depth(depth),
            final(self).direct_free_quota_pending_1g.view() == old(self).direct_free_quota_pending_1g.view() + if depth == old(self).ctn_depth { 1int } else { 0int },
            final(self).indirect_free_quota_pending_1g.view()
                == if depth < old(self).ctn_depth { old(self).indirect_free_quota_pending_1g.view().update(depth as int, *final(counter)) } else { old(self).indirect_free_quota_pending_1g.view() },
            *final(self) == (Thread { direct_free_quota_pending_1g: final(self).direct_free_quota_pending_1g, indirect_free_quota_pending_1g: final(self).indirect_free_quota_pending_1g, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        *counter = *counter + 1;
        if depth == self.ctn_depth {
            self.direct_free_quota_pending_1g = Ghost(*counter);
        } else {
            self.indirect_free_quota_pending_1g = Ghost(self.indirect_free_quota_pending_1g.view().update(depth as int, *counter));
        }
    }

    pub fn clear_free_quota_pending_1g(&mut self, depth: usize, counter: &mut usize)
        requires
            old(self).inv(),
            depth <= old(self).ctn_depth,
            *old(counter) == old(self).free_quota_pending_1g_at_depth(depth),
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == 0,
            final(self).free_quota_pending_1g_at_depth(depth) == 0,
            final(self).direct_free_quota_pending_1g.view() == if depth == old(self).ctn_depth { 0usize } else { old(self).direct_free_quota_pending_1g.view() },
            final(self).indirect_free_quota_pending_1g.view() == if depth < old(self).ctn_depth { old(self).indirect_free_quota_pending_1g.view().update(depth as int, 0usize) } else { old(self).indirect_free_quota_pending_1g.view() },
            *final(self) == (Thread { direct_free_quota_pending_1g: final(self).direct_free_quota_pending_1g, indirect_free_quota_pending_1g: final(self).indirect_free_quota_pending_1g, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        *counter = 0;
        if depth == self.ctn_depth {
            self.direct_free_quota_pending_1g = Ghost(0usize);
        } else {
            self.indirect_free_quota_pending_1g = Ghost(self.indirect_free_quota_pending_1g.view().update(depth as int, 0usize));
        }
    }

    /// Moves the direct pending 1G quota `counter` into this thread's 1G quota.
    pub fn refund_direct_free_quota_pending_1g(&mut self, counter: &mut usize)
        requires
            old(self).inv(),
            !(old(self).state is DANGLING),
            *old(counter) == old(self).direct_free_quota_pending_1g.view(),
            old(self).quota_1g + *old(counter) <= usize::MAX,
        ensures
            final(self).lock_minor_prefix() == old(self).lock_minor_prefix(),
            final(self).inv(),
            *final(counter) == 0,
            final(self).quota_1g == old(self).quota_1g + *old(counter),
            final(self).direct_free_quota_pending_1g.view() == 0,
            *final(self) == (Thread { quota_1g: final(self).quota_1g, direct_free_quota_pending_1g: final(self).direct_free_quota_pending_1g, ..*old(self) }),
    {
        proof { reveal(<Thread as LockMajorTrait>::lock_minor_prefix); }
        self.quota_1g = self.quota_1g + *counter;
        self.direct_free_quota_pending_1g = Ghost(0usize);
        *counter = 0;
    }
}
}
