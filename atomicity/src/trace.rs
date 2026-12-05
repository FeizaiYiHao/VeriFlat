//! Traces, sections and their phases, commit positions, serialization and observational equivalence.
use vstd::prelude::*;
use crate::*;

verus! {
pub type Trace<O, V> = Seq<(CpuId, SectionStep<O, V>)>;

/// `st0`, then each step of `t` applied in order; `t.len() + 1` states.
pub open spec fn trace_states<O, V>(st0: SectionState<O, V>, t: Trace<O, V>) -> Seq<SectionState<O, V>> decreases t.len() {
    if t.len() == 0 {
        seq![st0]
    } else {
        let prev = trace_states(st0, t.drop_last());
        prev.push(step_apply(prev.last(), t.last().0, t.last().1))
    }
}

pub open spec fn trace_valid<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>) -> bool {
    forall|i: int| 0 <= i < t.len() ==> #[trigger] step_enabled(trace_states(st0, t)[i], t[i].0, t[i].1)
}

/// The steps of `cpu` in `t`, in order.
pub open spec fn cpu_steps<O, V>(t: Trace<O, V>, cpu: CpuId) -> Seq<SectionStep<O, V>> decreases t.len() {
    if t.len() == 0 { Seq::empty() } else if t.last().0 == cpu { cpu_steps(t.drop_last(), cpu).push(t.last().1) } else { cpu_steps(t.drop_last(), cpu) }
}

/// `steps` split after each `Boundary`; every section is nonempty, and only the last one may lack a closing `Boundary`.
pub open spec fn sections<O, V>(steps: Seq<SectionStep<O, V>>) -> Seq<Seq<SectionStep<O, V>>> decreases steps.len() {
    if steps.len() == 0 {
        Seq::empty()
    } else {
        let prev = sections(steps.drop_last());
        if prev.len() == 0 || prev.last().last() is Boundary { prev.push(seq![steps.last()]) } else { prev.drop_last().push(prev.last().push(steps.last())) }
    }
}

/// The commit index: the first step whose mover is NonMover or Left; the last step of a section with neither.
pub open spec fn commit_index<O, V>(sec: Seq<SectionStep<O, V>>) -> int { commit_index_from(sec, 0) }

/// The first index from `k` on whose mover is NonMover or Left, or the last index.
pub open spec fn commit_index_from<O, V>(sec: Seq<SectionStep<O, V>>, k: int) -> int decreases sec.len() - k {
    if k >= sec.len() - 1 || mover(sec[k]) is NonMover || mover(sec[k]) is Left { k } else { commit_index_from(sec, k + 1) }
}

/// R* N? L*: every step before the commit index is Right or Both, the commit step is any mover, every step after it is Left or Both.
pub open spec fn section_well_phased<O, V>(sec: Seq<SectionStep<O, V>>) -> bool {
    &&& forall|j: int| #![trigger sec[j]] 0 <= j < commit_index(sec) ==> mover(sec[j]) is Right || mover(sec[j]) is Both
    &&& forall|j: int| #![trigger sec[j]] commit_index(sec) < j < sec.len() ==> mover(sec[j]) is Left || mover(sec[j]) is Both
}

pub open spec fn well_phased<O, V>(t: Trace<O, V>, cpu: CpuId) -> bool {
    forall|k: int| 0 <= k < sections(cpu_steps(t, cpu)).len() ==> #[trigger] section_well_phased(sections(cpu_steps(t, cpu))[k])
}

/// The global index of the first step of the section that `t[i]` belongs to.
pub open spec fn section_start<O, V>(t: Trace<O, V>, i: int) -> int { section_start_from(t, t[i].0, i - 1, i) }

/// Scanning back from `j`: `first` if `t[j]` is a `Boundary` of `cpu` or `j` is before the trace, else the earliest step of
/// `cpu` reached.
pub open spec fn section_start_from<O, V>(t: Trace<O, V>, cpu: CpuId, j: int, first: int) -> int decreases j + 1 {
    if j < 0 || (t[j].0 == cpu && t[j].1 is Boundary) { first } else if t[j].0 == cpu { section_start_from(t, cpu, j - 1, j) } else { section_start_from(t, cpu, j - 1, first) }
}

/// The global index of the commit step of the section that `t[i]` belongs to.
pub open spec fn commit_position<O, V>(t: Trace<O, V>, i: int) -> int { commit_position_from(t, t[i].0, section_start(t, i), section_start(t, i)) }

/// Scanning forward from `j` over the steps of `cpu`: the first NonMover, Left or `Boundary` step, or `last`, the last step
/// of `cpu` seen, at the end of the trace.
pub open spec fn commit_position_from<O, V>(t: Trace<O, V>, cpu: CpuId, j: int, last: int) -> int decreases t.len() - j {
    if j >= t.len() {
        last
    } else if t[j].0 != cpu {
        commit_position_from(t, cpu, j + 1, last)
    } else if mover(t[j].1) is NonMover || mover(t[j].1) is Left || t[j].1 is Boundary {
        j
    } else {
        commit_position_from(t, cpu, j + 1, j)
    }
}

/// `x` inserted into the key-sorted `s` after every element whose key is at most its own.
pub open spec fn insert_by_key<A>(s: Seq<(int, A)>, x: (int, A)) -> Seq<(int, A)> decreases s.len() {
    if s.len() == 0 { seq![x] } else if s.last().0 <= x.0 { s.push(x) } else { insert_by_key(s.drop_last(), x).push(s.last()) }
}

/// Stable insertion sort by key.
pub open spec fn sort_by_key<A>(s: Seq<(int, A)>) -> Seq<(int, A)> decreases s.len() {
    if s.len() == 0 { s } else { insert_by_key(sort_by_key(s.drop_last()), s.last()) }
}

/// Stable reorder of `t` by the commit position of each step's original index.
pub open spec fn serialize<O, V>(t: Trace<O, V>) -> Trace<O, V> {
    sort_by_key(Seq::new(t.len(), |i: int| (commit_position(t, i), t[i]))).map_values(|e: (int, (CpuId, SectionStep<O, V>))| e.1)
}

/// Every section occupies a contiguous range: the commit positions never decrease along the trace.
pub open spec fn serial<O, V>(t: Trace<O, V>) -> bool {
    forall|i: int, j: int| 0 <= i < j < t.len() ==> #[trigger] commit_position(t, i) <= #[trigger] commit_position(t, j)
}

/// The number of pairs `i < j` whose keys are out of order.
pub open spec fn key_inversions(keys: Seq<int>) -> nat decreases keys.len() {
    if keys.len() == 0 { 0 } else { key_inversions(keys.drop_last()) + keys.drop_last().filter(|k: int| k > keys.last()).len() }
}

/// The number of pairs `i < j` of `t` whose commit positions are out of order.
pub open spec fn inversions<O, V>(t: Trace<O, V>) -> nat { key_inversions(Seq::new(t.len(), |i: int| commit_position(t, i))) }

/// Each step of `cpu` with what it observes in the state it runs in.
pub open spec fn cpu_observations<O, V>(st0: SectionState<O, V>, t: Trace<O, V>, cpu: CpuId) -> Seq<(SectionStep<O, V>, Observation<V>)> decreases t.len() {
    if t.len() == 0 {
        Seq::empty()
    } else {
        let prev = cpu_observations(st0, t.drop_last(), cpu);
        if t.last().0 == cpu { prev.push((t.last().1, step_observes(trace_states(st0, t.drop_last()).last(), cpu, t.last().1))) } else { prev }
    }
}

/// Each cpu sees the same steps with the same observations in both traces.
pub open spec fn traces_equivalent<O, V>(st0: SectionState<O, V>, t1: Trace<O, V>, t2: Trace<O, V>) -> bool {
    forall|cpu: CpuId| #[trigger] cpu_observations(st0, t1, cpu) == cpu_observations(st0, t2, cpu)
}
}
