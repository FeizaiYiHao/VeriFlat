use vstd::prelude::*;
verus! {
use crate::*;

impl PageTable {
    pub proof fn table_pages_wf_cr3_at(&self)
        requires self.table_pages_wf()
        ensures page_ptr_valid(self.cr3)
    { reveal(PageTable::table_pages_wf); }

    pub proof fn kernel_entries_wf_l4_end_valid_at(&self)
        requires self.kernel_entries_wf()
        ensures pei_valid(self.kernel_l4_end)
    { reveal(PageTable::kernel_entries_wf); }

    pub proof fn kernel_entries_wf_len_at(&self)
        requires self.kernel_entries_wf()
        ensures
            pei_valid(self.kernel_l4_end),
            self.kernel_entries.view().len() == self.kernel_l4_end as nat,
    { reveal(PageTable::kernel_entries_wf); }
}
}
