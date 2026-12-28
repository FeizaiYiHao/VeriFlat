use vstd::prelude::*;

verus! {
use crate::*;

impl PageMap {
    /// Operation-state summary of `set_unpublished`: word `index` becomes `raw` and entry `index` becomes `entry`; every other
    /// word and entry is unchanged.
    pub(super) open spec fn set_unpublished_eof_transition_framing(pre: PageMap, post: PageMap, index: usize, entry: PageEntry, raw: usize) -> bool {
        &&& post.ar.view() =~= pre.ar.view().update(index as int, raw)
        &&& post.spec_seq.view() =~= pre.spec_seq.view().update(index as int, entry)
    }

    /// EOF closure of `set_unpublished`: the written page is well formed.
    pub(super) proof fn set_unpublished_eof_wf(pre: PageMap, post: PageMap, index: usize, entry: PageEntry, raw: usize)
        requires
            pre.wf(),
            pei_valid(index),
            entry.perm.kernel_present ==> mem_valid(entry.addr),
            usize2page_entry(raw) =~= entry,
            post.ar.wf(),
            Self::set_unpublished_eof_transition_framing(pre, post, index, entry, raw),
        ensures post.wf(),
    {
        broadcast use PageMap::set_unpublished_eof_wf_at;
        reveal(PageMap::spec_index);
    }

    /// EOF closure of `set_unpublished`: entry `i` of the written page decodes from its word, and a kernel_present entry names a
    /// valid frame.
    pub(super) broadcast proof fn set_unpublished_eof_wf_at(pre: PageMap, post: PageMap, index: usize, entry: PageEntry, raw: usize, i: usize)
        requires
            pre.wf(),
            pei_valid(index),
            entry.perm.kernel_present ==> mem_valid(entry.addr),
            usize2page_entry(raw) =~= entry,
            Self::set_unpublished_eof_transition_framing(pre, post, index, entry, raw),
        ensures
            #![trigger Self::set_unpublished_eof_transition_framing(pre, post, index, entry, raw), post.ar.view().spec_index(i as int)]
            #![trigger Self::set_unpublished_eof_transition_framing(pre, post, index, entry, raw), post.spec_seq.view().spec_index(i as int)]
            pei_valid(i) ==> usize2page_entry(post.ar.view().spec_index(i as int)) =~= post.spec_seq.view().spec_index(i as int),
            pei_valid(i) && post.spec_seq.view().spec_index(i as int).perm.kernel_present ==> mem_valid(post.spec_seq.view().spec_index(i as int).addr),
    {
        if pei_valid(i) { pre.wf_at(i); }
    }

    /// Operation-state summary of `set_internal`: word `index` becomes `raw` and entry `index` becomes `entry`; every other word
    /// and entry is unchanged.
    pub(super) open spec fn set_internal_eof_transition_framing(pre: PageMap, post: PageMap, index: usize, entry: PageEntry, raw: usize) -> bool {
        &&& post.ar.view() =~= pre.ar.view().update(index as int, raw)
        &&& post.spec_seq.view() =~= pre.spec_seq.view().update(index as int, entry)
    }

    /// EOF closure of `set_internal`: the written page is well formed.
    pub(super) proof fn set_internal_eof_wf(pre: PageMap, post: PageMap, index: usize, entry: PageEntry, raw: usize)
        requires
            pre.wf(),
            pei_valid(index),
            mem_valid(entry.addr),
            usize2page_entry(raw) =~= entry,
            post.ar.wf(),
            Self::set_internal_eof_transition_framing(pre, post, index, entry, raw),
        ensures post.wf(),
    {
        broadcast use PageMap::set_internal_eof_wf_at;
        reveal(PageMap::spec_index);
    }

    /// EOF closure of `set_internal`: entry `i` of the written page decodes from its word, and a kernel_present entry names a valid
    /// frame.
    pub(super) broadcast proof fn set_internal_eof_wf_at(pre: PageMap, post: PageMap, index: usize, entry: PageEntry, raw: usize, i: usize)
        requires
            pre.wf(),
            pei_valid(index),
            mem_valid(entry.addr),
            usize2page_entry(raw) =~= entry,
            Self::set_internal_eof_transition_framing(pre, post, index, entry, raw),
        ensures
            #![trigger Self::set_internal_eof_transition_framing(pre, post, index, entry, raw), post.ar.view().spec_index(i as int)]
            #![trigger Self::set_internal_eof_transition_framing(pre, post, index, entry, raw), post.spec_seq.view().spec_index(i as int)]
            pei_valid(i) ==> usize2page_entry(post.ar.view().spec_index(i as int)) =~= post.spec_seq.view().spec_index(i as int),
            pei_valid(i) && post.spec_seq.view().spec_index(i as int).perm.kernel_present ==> mem_valid(post.spec_seq.view().spec_index(i as int).addr),
    {
        if pei_valid(i) { pre.wf_at(i); }
    }
}
} // verus!
