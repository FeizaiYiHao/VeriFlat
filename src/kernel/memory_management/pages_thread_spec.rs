use vstd::prelude::*;
use crate::*;

verus! {
/// Every thread sits on an AsThread page. The converse follows from page_object_owner_wf (page_object_owner_wf_object_at).
#[verifier::opaque]
pub open spec fn thread_pages_wf(thrd_mp: ThreadLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|t: RwLockThreadPtr|
        #![trigger pg_arr.spec_index(page_ptr2page_index(t))]
        #![trigger thrd_mp.dom().contains(t)]
        thrd_mp.dom().contains(t)
            ==>
            page_ptr_valid(t)
            && (pg_arr.spec_index(page_ptr2page_index(t)).view().view().state matches PageState::Allocated4k { state: Allocated4kPageState::AsThread })
}

/// Thread `thrd_ptr` sits on a valid page marked as a thread page.
pub proof fn thread_pages_wf_at(thrd_mp: ThreadLockedMap, pg_arr: PageLockedArray, thrd_ptr: RwLockThreadPtr)
    requires
        thread_pages_wf(thrd_mp, pg_arr),
        thrd_mp.dom().contains(thrd_ptr),
    ensures
        page_ptr_valid(thrd_ptr),
        pg_arr.spec_index(page_ptr2page_index(thrd_ptr)).view().view().state matches PageState::Allocated4k { state: Allocated4kPageState::AsThread },
{ reveal(thread_pages_wf); }

/// Page `pg_ptr` is a thread only if it is a valid page marked as a thread page.
pub proof fn thread_pages_wf_page_at(thrd_mp: ThreadLockedMap, pg_arr: PageLockedArray, pg_ptr: PagePtr)
    requires thread_pages_wf(thrd_mp, pg_arr),
    ensures thrd_mp.dom().contains(pg_ptr) ==> page_ptr_valid(pg_ptr) && (pg_arr.spec_index(page_ptr2page_index(pg_ptr)).view().view().state matches PageState::Allocated4k { state: Allocated4kPageState::AsThread }),
{ reveal(thread_pages_wf); }
}
