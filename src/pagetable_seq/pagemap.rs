use vstd::prelude::*;
verus! {
use crate::*;
use super::entry::*;

/// Concrete page-table page.
///
/// Verus requires these representation fields to remain public because public
/// open specs mention them; making even one field private makes the whole type
/// opaque in public contracts. The fields are public for specs only: after a
/// page is linked into a table, `page_map_set_published` is its only exec writer.
pub struct PageMap {
    pub ar: Array<usize, 512>,
    pub spec_seq: Ghost<Seq<PageEntry>>,
}

impl PageMap {
    pub open spec fn wf(&self) -> bool {
        &&& self.ar.wf()
        &&& self.spec_seq.view().len() == 512
        &&& forall|i: usize|
            #![trigger usize2page_entry(self.ar.view().spec_index(i as int))]
            pei_valid(i) ==> (usize2page_entry(self.ar.view().spec_index(i as int)) =~= self.spec_index(i))
        &&& forall|i: usize|
            #![trigger self.spec_seq.view().spec_index(i as int).perm.kernel_present]
            pei_valid(i)
                && self.spec_seq.view().spec_index(i as int).perm.kernel_present
                ==>
                mem_valid(self.spec_seq.view().spec_index(i as int).addr)
    }

    pub proof fn wf_at(&self, index: usize)
        requires
            self.wf(),
            pei_valid(index),
        ensures usize2page_entry(self.ar.view().spec_index(index as int)) =~= self.spec_seq.view().spec_index(index as int),
    { reveal(PageMap::spec_index); }

    pub open spec fn view(&self) -> Seq<PageEntry> { self.spec_seq.view() }

    #[verifier::opaque]
    pub open spec fn spec_index(&self, index: usize) -> PageEntry
        recommends
            pei_valid(index),
    {
        self.view().spec_index(index as int)
    }

    pub open spec fn is_empty(&self) -> bool
        recommends
            self.wf(),
    {
        forall|x: u16| #![auto] pei_valid(x as usize) ==> !self.spec_seq.view().spec_index(x as int).perm.present
    }

    pub(super) fn set_unpublished(&mut self, index: usize, value: PageEntry)
        requires
            old(self).wf(),
            pei_valid(index),
            value.perm.present ==> value.perm.kernel_present,
            value.perm.kernel_present ==> mem_valid(value.addr),
            value.perm.kernel_present == false ==> value.is_empty(),
        ensures
            final(self).wf(),
            final(self).view() =~= old(self).view().update(index as int, value),
    {
        proof { reveal(PageMap::spec_index); }
        if value.perm.kernel_present == false {
            self.ar.set(index, 0usize);
            proof { spec_usize2page_entry_zero_is_empty(); self.spec_seq = Ghost(self.spec_seq.view().update(index as int, usize2page_entry(0usize))); }
            proof { Self::set_unpublished_eof_wf(*old(self), *self, index, usize2page_entry(0usize), 0usize); }
            return;
        } else {
            let u = page_entry2usize(&value);
            self.ar.set(index, u);
            proof { self.spec_seq = Ghost(self.spec_seq.view().update(index as int, value)); }
            proof { Self::set_unpublished_eof_wf(*old(self), *self, index, value, u); }
            return;
        }
    }

    /// Internal exact writer used by the PointsTo-level offline/published gates.
    /// For an already-published page, callers must go through
    /// `page_map_set_published`, which carries the LocalContext phase contract;
    /// offline construction instead goes through `set_unpublished`.
    pub(super) fn set_internal(&mut self, index: usize, value: PageEntry)
        requires
            old(self).wf(),
            pei_valid(index),
            mem_valid(value.addr),
        ensures
            final(self).wf(),
            final(self).view() =~= old(self).view().update(index as int, value),
            forall|i: usize| #![trigger final(self).spec_index(i)] pei_valid(i) && i != index ==> final(self).spec_index(i) =~= old(self).spec_index(i),
            final(self).spec_index(index) =~= value,
    {
        proof { reveal(PageMap::spec_index); }
        let u = page_entry2usize(&value);
        self.ar.set(index, u);
        proof { self.spec_seq = Ghost(self.spec_seq.view().update(index as int, value)); }
        proof { Self::set_internal_eof_wf(*old(self), *self, index, value, u); }
    }

    pub fn index(&self, index: usize) -> (ret: PageEntry)
        requires
            self.wf(),
            pei_valid(index),
        ensures
            ret =~= self.spec_index(index),
            mem_valid(ret.addr),
    {
        proof { reveal(PageMap::spec_index); }
        return usize2page_entry(*self.ar.get(index));
    }

    pub fn get(&self, index: usize) -> (ret: PageEntry)
        requires
            self.wf(),
            pei_valid(index),
        ensures
            ret =~= self.spec_index(index),
            mem_valid(ret.addr),
    {
        return self.index(index);
    }
}
} // verus!
