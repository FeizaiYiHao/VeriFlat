use vstd::prelude::*;
use crate::*;

verus! {
/// Every CPU set sits on an AsCpuSet page. The converse follows from page_object_owner_wf (page_object_owner_wf_object_at).
#[verifier::opaque]
pub open spec fn cpu_set_pages_wf(cpu_set_mp: CpuSetLockedMap, pg_arr: PageLockedArray) -> bool {
    forall|cpu_set_ptr: RwLockCpuSetPtr|
        #![trigger cpu_set_mp.dom().contains(cpu_set_ptr)]
        #![trigger pg_arr.spec_index(page_ptr2page_index(cpu_set_ptr)).view().view().state]
        cpu_set_mp.dom().contains(cpu_set_ptr)
            ==>
            page_ptr_valid(cpu_set_ptr)
            && (pg_arr.spec_index(page_ptr2page_index(cpu_set_ptr)).view().view().state matches PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet })
}

pub proof fn cpu_set_pages_wf_at(cpu_set_mp: CpuSetLockedMap, pg_arr: PageLockedArray, cpu_set_ptr: RwLockCpuSetPtr)
    requires cpu_set_pages_wf(cpu_set_mp, pg_arr)
    ensures
        cpu_set_mp.dom().contains(cpu_set_ptr)
            ==> page_ptr_valid(cpu_set_ptr)
            && (pg_arr.spec_index(page_ptr2page_index(cpu_set_ptr)).view().view().state matches PageState::Allocated4k { state: Allocated4kPageState::AsCpuSet }),
{ reveal(cpu_set_pages_wf); }
}
