//! Lipton's reduction over the section model: a well-phased valid trace is equivalent to its serialization.
use vstd::prelude::*;
use crate::*;
use crate::movers::*;

verus! {
pub proof fn trace_states_implies_len_first_and_steps<O, V>(st0: SectionState<O, V>, t: Trace<O, V>)
    ensures
        trace_states(st0, t).len() == t.len() + 1,
        trace_states(st0, t)[0] == st0,
        forall|k: int| 1 <= k <= t.len() ==> #[trigger] trace_states(st0, t)[k] == step_apply(trace_states(st0, t)[k - 1], t[k - 1].0, t[k - 1].1),
    decreases t.len(),
{
    if t.len() > 0 { trace_states_implies_len_first_and_steps(st0, t.drop_last()); }
}

pub proof fn trace_concat_implies_trace_states_concat<O, V>(st0: SectionState<O, V>, p: Trace<O, V>, r: Trace<O, V>)
    ensures
        trace_states(st0, p + r).len() == p.len() + r.len() + 1,
        trace_states(st0, p).len() == p.len() + 1,
        trace_states(trace_states(st0, p).last(), r).len() == r.len() + 1,
        forall|k: int| #![trigger trace_states(st0, p + r)[k]] #![trigger trace_states(st0, p)[k]] 0 <= k <= p.len() ==> trace_states(st0, p + r)[k] == trace_states(st0, p)[k],
        forall|k: int| #![trigger trace_states(st0, p + r)[k]] p.len() <= k <= p.len() + r.len() ==> trace_states(st0, p + r)[k] == trace_states(trace_states(st0, p).last(), r)[k - p.len()],
        forall|k: int| #![trigger trace_states(trace_states(st0, p).last(), r)[k]] 0 <= k <= r.len() ==> trace_states(st0, p + r)[p.len() + k] == trace_states(trace_states(st0, p).last(), r)[k],
    decreases r.len(),
{
    trace_states_implies_len_first_and_steps(st0, p);
    if r.len() > 0 {
        assert((p + r).drop_last() =~= p + r.drop_last());
        trace_concat_implies_trace_states_concat(st0, p, r.drop_last());
    }
}

pub proof fn trace_concat_implies_cpu_observations_concat<O, V>(st0: SectionState<O, V>, p: Trace<O, V>, r: Trace<O, V>)
    ensures
        forall|c: CpuId| #![trigger cpu_observations(st0, p + r, c)] #![trigger cpu_observations(st0, p, c)]
            cpu_observations(st0, p + r, c) == cpu_observations(st0, p, c) + cpu_observations(trace_states(st0, p).last(), r, c),
    decreases r.len(),
{
    if r.len() > 0 {
        assert((p + r).drop_last() =~= p + r.drop_last());
        trace_concat_implies_cpu_observations_concat(st0, p, r.drop_last());
        trace_concat_implies_trace_states_concat(st0, p, r.drop_last());
    }
}

pub proof fn trace_concat_implies_trace_valid_iff<O: CoveredBy, V>(st0: SectionState<O, V>, p: Trace<O, V>, r: Trace<O, V>)
    ensures trace_valid(st0, p + r) <==> trace_valid(st0, p) && trace_valid(trace_states(st0, p).last(), r),
{
    trace_concat_implies_trace_states_concat(st0, p, r);
    assert(forall|k: int| 0 <= k < p.len() ==> #[trigger] p[k] == (p + r)[k]);
    assert(forall|k: int| 0 <= k < r.len() ==> #[trigger] r[k] == (p + r)[p.len() + k]);
}

pub proof fn trace_valid_and_hierarchy_wf_implies_hierarchy_wf_at_states_before<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>, n: int)
    requires hierarchy_wf(st0), trace_valid(st0, t), 0 <= n <= t.len() + 1,
    ensures forall|k: int| 0 <= k < n ==> #[trigger] hierarchy_wf(trace_states(st0, t)[k]),
    decreases n,
{
    trace_states_implies_len_first_and_steps(st0, t);
    if n > 1 {
        trace_valid_and_hierarchy_wf_implies_hierarchy_wf_at_states_before(st0, t, n - 1);
        step_enabled_and_hierarchy_wf_implies_hierarchy_wf_after(trace_states(st0, t)[n - 2], t[n - 2].0, t[n - 2].1);
    }
}

pub proof fn trace_concat_implies_cpu_steps_concat<O, V>(p: Trace<O, V>, r: Trace<O, V>)
    ensures forall|c: CpuId| #![trigger cpu_steps(p + r, c)] #![trigger cpu_steps(p, c)] cpu_steps(p + r, c) == cpu_steps(p, c) + cpu_steps(r, c),
    decreases r.len(),
{
    if r.len() > 0 {
        assert((p + r).drop_last() =~= p + r.drop_last());
        trace_concat_implies_cpu_steps_concat(p, r.drop_last());
    }
}

/// The position of `t[i]` among the steps of its cpu.
pub open spec fn cpu_index<O, V>(t: Trace<O, V>, i: int) -> int { cpu_steps(t.take(i), t[i].0).len() as int }

pub proof fn step_implies_cpu_steps_entry_at_cpu_index<O, V>(t: Trace<O, V>, i: int)
    requires 0 <= i < t.len(),
    ensures
        0 <= cpu_index(t, i) < cpu_steps(t, t[i].0).len(),
        cpu_steps(t, t[i].0)[cpu_index(t, i)] == t[i].1,
        cpu_steps(t.take(i + 1), t[i].0) == cpu_steps(t.take(i), t[i].0).push(t[i].1),
        forall|c: CpuId| c != t[i].0 ==> #[trigger] cpu_steps(t.take(i + 1), c) == cpu_steps(t.take(i), c),
{
    assert(t.take(i + 1).drop_last() =~= t.take(i));
    assert(t =~= t.take(i + 1) + t.skip(i + 1));
    trace_concat_implies_cpu_steps_concat(t.take(i + 1), t.skip(i + 1));
}

pub proof fn earlier_step_of_same_cpu_implies_cpu_index_lt<O, V>(t: Trace<O, V>, i: int, j: int)
    requires 0 <= i < j < t.len(), t[i].0 == t[j].0,
    ensures cpu_index(t, i) < cpu_index(t, j),
{
    assert(t.take(j) =~= t.take(i + 1) + t.subrange(i + 1, j));
    step_implies_cpu_steps_entry_at_cpu_index(t, i);
    trace_concat_implies_cpu_steps_concat(t.take(i + 1), t.subrange(i + 1, j));
}

/// The global index of the `p`-th step of `cpu` from `j` on, or `t.len()`.
pub open spec fn global_index_from<O, V>(t: Trace<O, V>, cpu: CpuId, p: int, j: int) -> int decreases t.len() - j {
    if j >= t.len() { t.len() as int } else if t[j].0 == cpu { if p == 0 { j } else { global_index_from(t, cpu, p - 1, j + 1) } } else { global_index_from(t, cpu, p, j + 1) }
}

/// The global index of the `p`-th step of `cpu`.
pub open spec fn global_index<O, V>(t: Trace<O, V>, cpu: CpuId, p: int) -> int { global_index_from(t, cpu, p, 0) }

pub proof fn cpu_index_implies_global_index_from_inverse<O, V>(t: Trace<O, V>, j: int, k: int)
    requires 0 <= j <= k < t.len(),
    ensures global_index_from(t, t[k].0, cpu_index(t, k) - cpu_steps(t.take(j), t[k].0).len(), j) == k,
    decreases k - j,
{
    step_implies_cpu_steps_entry_at_cpu_index(t, j);
    if j < k {
        assert(t.take(k) =~= t.take(j + 1) + t.subrange(j + 1, k));
        trace_concat_implies_cpu_steps_concat(t.take(j + 1), t.subrange(j + 1, k));
        cpu_index_implies_global_index_from_inverse(t, j + 1, k);
    }
}

pub proof fn cpu_index_implies_global_index_inverse<O, V>(t: Trace<O, V>, k: int)
    requires 0 <= k < t.len(),
    ensures global_index(t, t[k].0, cpu_index(t, k)) == k,
{
    cpu_index_implies_global_index_from_inverse(t, 0, k);
}

/// The start of the section of position `m` in `steps`: the position after the last `Boundary` before `m`.
pub open spec fn section_start_flat<O, V>(steps: Seq<SectionStep<O, V>>, m: int) -> int decreases m {
    if m <= 0 || steps[m - 1] is Boundary { m } else { section_start_flat(steps, m - 1) }
}

/// The end of the section starting at `a`: the position after the first `Boundary` at or after `a`, or `steps.len()`.
pub open spec fn section_end_flat<O, V>(steps: Seq<SectionStep<O, V>>, a: int) -> int decreases steps.len() - a {
    if a >= steps.len() { steps.len() as int } else if steps[a] is Boundary { a + 1 } else { section_end_flat(steps, a + 1) }
}

pub proof fn section_start_flat_implies_bounds_and_no_boundary_before<O, V>(steps: Seq<SectionStep<O, V>>, m: int)
    requires 0 <= m,
    ensures
        0 <= section_start_flat(steps, m) <= m,
        section_start_flat(steps, m) == 0 || steps[section_start_flat(steps, m) - 1] is Boundary,
        forall|q: int| #![trigger steps[q]] section_start_flat(steps, m) <= q < m ==> !(steps[q] is Boundary),
        forall|q: int| #![trigger section_start_flat(steps, q)] section_start_flat(steps, m) <= q <= m ==> section_start_flat(steps, q) == section_start_flat(steps, m),
    decreases m,
{
    if !(m <= 0 || steps[m - 1] is Boundary) { section_start_flat_implies_bounds_and_no_boundary_before(steps, m - 1); }
}

pub proof fn section_end_flat_implies_bounds_and_no_boundary_inside<O, V>(steps: Seq<SectionStep<O, V>>, a: int)
    requires 0 <= a <= steps.len(),
    ensures
        a <= section_end_flat(steps, a) <= steps.len(),
        a < steps.len() ==> a < section_end_flat(steps, a),
        section_end_flat(steps, a) == steps.len() || steps[section_end_flat(steps, a) - 1] is Boundary,
        forall|q: int| #![trigger steps[q]] a <= q < section_end_flat(steps, a) - 1 ==> !(steps[q] is Boundary),
    decreases steps.len() - a,
{
    if a < steps.len() && !(steps[a] is Boundary) { section_end_flat_implies_bounds_and_no_boundary_inside(steps, a + 1); }
}

pub proof fn no_boundary_before_implies_section_start_flat_eq<O, V>(steps: Seq<SectionStep<O, V>>, a: int, q: int)
    requires 0 <= a <= q, a == 0 || steps[a - 1] is Boundary, forall|k: int| #![trigger steps[k]] a <= k < q ==> !(steps[k] is Boundary),
    ensures section_start_flat(steps, q) == a,
    decreases q - a,
{
    if a < q { no_boundary_before_implies_section_start_flat_eq(steps, a, q - 1); }
}

pub proof fn no_boundary_before_implies_section_start_flat_constant<O, V>(steps: Seq<SectionStep<O, V>>, a: int, e: int)
    requires 0 <= a < e, a == 0 || steps[a - 1] is Boundary, forall|q: int| #![trigger steps[q]] a <= q < e - 1 ==> !(steps[q] is Boundary),
    ensures forall|q: int| #![trigger section_start_flat(steps, q)] a <= q < e ==> section_start_flat(steps, q) == a,
    decreases e - a,
{
    if a + 1 < e { no_boundary_before_implies_section_start_flat_constant(steps, a, e - 1); }
    no_boundary_before_implies_section_start_flat_eq(steps, a, e - 1);
}

pub proof fn nonempty_implies_sections_last_last_eq_last<O, V>(steps: Seq<SectionStep<O, V>>)
    requires steps.len() > 0,
    ensures sections(steps).len() > 0, sections(steps).last().len() > 0, sections(steps).last().last() == steps.last(),
{
}

pub proof fn boundary_terminated_prefix_implies_sections_concat<O, V>(p: Seq<SectionStep<O, V>>, r: Seq<SectionStep<O, V>>)
    requires p.len() == 0 || p.last() is Boundary,
    ensures sections(p + r) == sections(p) + sections(r),
    decreases r.len(),
{
    if r.len() > 0 {
        assert((p + r).drop_last() =~= p + r.drop_last());
        boundary_terminated_prefix_implies_sections_concat(p, r.drop_last());
        if p.len() > 0 { nonempty_implies_sections_last_last_eq_last(p); }
    }
}

pub proof fn no_inner_boundary_implies_sections_singleton<O, V>(sec: Seq<SectionStep<O, V>>)
    requires sec.len() > 0, forall|q: int| #![trigger sec[q]] 0 <= q < sec.len() - 1 ==> !(sec[q] is Boundary),
    ensures sections(sec) == seq![sec],
    decreases sec.len(),
{
    if sec.len() == 1 {
        assert(seq![sec.last()] =~= sec);
        assert(sections(sec) == seq![sec]) by { reveal_with_fuel(sections, 2); };
    } else {
        no_inner_boundary_implies_sections_singleton(sec.drop_last());
        assert(sec.drop_last().push(sec.last()) =~= sec);
    }
}

pub proof fn section_bounds_implies_sections_entry<O, V>(steps: Seq<SectionStep<O, V>>, a: int, e: int)
    requires
        0 <= a < e <= steps.len(), a == 0 || steps[a - 1] is Boundary, e == steps.len() || steps[e - 1] is Boundary,
        forall|q: int| #![trigger steps[q]] a <= q < e - 1 ==> !(steps[q] is Boundary),
    ensures sections(steps.take(a)).len() < sections(steps).len(), sections(steps)[sections(steps.take(a)).len() as int] == steps.subrange(a, e),
{
    let sec = steps.subrange(a, e);
    no_inner_boundary_implies_sections_singleton(sec);
    if e == steps.len() {
        assert(steps =~= steps.take(a) + sec);
        boundary_terminated_prefix_implies_sections_concat(steps.take(a), sec);
    } else {
        assert(steps =~= steps.take(a) + (sec + steps.skip(e)));
        boundary_terminated_prefix_implies_sections_concat(steps.take(a), sec + steps.skip(e));
        boundary_terminated_prefix_implies_sections_concat(sec, steps.skip(e));
    }
}

pub proof fn commit_index_from_implies_bounds<O, V>(sec: Seq<SectionStep<O, V>>, k: int)
    requires 0 <= k < sec.len(),
    ensures k <= commit_index_from(sec, k) < sec.len(),
    decreases sec.len() - k,
{
    if !(k >= sec.len() - 1 || mover(sec[k]) is NonMover || mover(sec[k]) is Left) { commit_index_from_implies_bounds(sec, k + 1); }
}

pub proof fn section_start_from_implies_cpu_index_eq_section_start_flat<O, V>(t: Trace<O, V>, c: CpuId, j: int, first: int)
    requires 0 <= first < t.len(), t[first].0 == c, -1 <= j < first, cpu_steps(t.take(j + 1), c).len() == cpu_index(t, first),
    ensures ({
        let g = section_start_from(t, c, j, first);
        &&& 0 <= g <= first
        &&& t[g].0 == c
        &&& cpu_index(t, g) == section_start_flat(cpu_steps(t, c), cpu_index(t, first))
    }),
    decreases j + 1,
{
    if j >= 0 {
        step_implies_cpu_steps_entry_at_cpu_index(t, j);
        if t[j].0 != c {
            section_start_from_implies_cpu_index_eq_section_start_flat(t, c, j - 1, first);
        } else if !(t[j].1 is Boundary) {
            section_start_from_implies_cpu_index_eq_section_start_flat(t, c, j - 1, j);
        }
    }
}

pub proof fn no_cpu_step_from_implies_commit_position_from_eq_last<O, V>(t: Trace<O, V>, c: CpuId, j: int, last: int)
    requires 0 <= j, cpu_steps(t.skip(j), c).len() == 0,
    ensures commit_position_from(t, c, j, last) == last,
    decreases t.len() - j,
{
    if j < t.len() {
        assert(t.skip(j) =~= seq![t[j]] + t.skip(j + 1));
        trace_concat_implies_cpu_steps_concat(seq![t[j]], t.skip(j + 1));
        no_cpu_step_from_implies_commit_position_from_eq_last(t, c, j + 1, last);
    }
}

pub proof fn commit_position_from_implies_cpu_index_eq_commit_index_from<O, V>(t: Trace<O, V>, c: CpuId, j: int, last: int, a: int, e: int)
    requires
        0 <= last < j <= t.len(), t[last].0 == c, cpu_steps(t.take(j), c).len() == cpu_index(t, last) + 1,
        0 <= a < e <= cpu_steps(t, c).len(), e == cpu_steps(t, c).len() || cpu_steps(t, c)[e - 1] is Boundary,
        forall|q: int| #![trigger cpu_steps(t, c)[q]] a <= q < e - 1 ==> !(cpu_steps(t, c)[q] is Boundary),
        a <= cpu_index(t, last) < e - 1,
    ensures ({
        let g = commit_position_from(t, c, j, last);
        &&& 0 <= g < t.len()
        &&& t[g].0 == c
        &&& cpu_index(t, g) == a + commit_index_from(cpu_steps(t, c).subrange(a, e), cpu_index(t, last) + 1 - a)
    }),
    decreases t.len() - j,
{
    let s = cpu_steps(t, c);
    let sec = s.subrange(a, e);
    let k = cpu_index(t, last) + 1 - a;
    if j >= t.len() {
        assert(t.take(j) =~= t);
    } else {
        step_implies_cpu_steps_entry_at_cpu_index(t, j);
        if t[j].0 != c {
            commit_position_from_implies_cpu_index_eq_commit_index_from(t, c, j + 1, last, a, e);
        } else if !(mover(t[j].1) is NonMover || mover(t[j].1) is Left || t[j].1 is Boundary) {
            if k == sec.len() - 1 {
                assert(t =~= t.take(j + 1) + t.skip(j + 1));
                trace_concat_implies_cpu_steps_concat(t.take(j + 1), t.skip(j + 1));
                no_cpu_step_from_implies_commit_position_from_eq_last(t, c, j + 1, j);
            } else {
                commit_position_from_implies_cpu_index_eq_commit_index_from(t, c, j + 1, j, a, e);
            }
        }
    }
}

/// `commit_position(t, k)` is the step of the cpu of `t[k]` at the commit index of the section of `t[k]` among that
/// cpu's steps, which `sections` produces as the entry after the sections of the steps before it.
pub open spec fn commit_position_matches_section_commit_index<O, V>(t: Trace<O, V>, k: int) -> bool {
    let c = t[k].0;
    let s = cpu_steps(t, c);
    let m = cpu_index(t, k);
    let a = section_start_flat(s, m);
    let e = section_end_flat(s, a);
    let cp = commit_position(t, k);
    &&& 0 <= a <= m < e <= s.len()
    &&& a == 0 || s[a - 1] is Boundary
    &&& forall|q: int| #![trigger s[q]] a <= q < e - 1 ==> !(s[q] is Boundary)
    &&& e == s.len() || s[e - 1] is Boundary
    &&& 0 <= cp < t.len()
    &&& t[cp].0 == c
    &&& a <= cpu_index(t, cp) < e
    &&& cpu_index(t, cp) == a + commit_index(s.subrange(a, e))
    &&& section_start_flat(s, cpu_index(t, cp)) == a
    &&& cp == global_index(t, c, cpu_index(t, cp))
    &&& sections(s.take(a)).len() < sections(s).len()
    &&& sections(s)[sections(s.take(a)).len() as int] == s.subrange(a, e)
}

pub proof fn step_implies_commit_position_matches_section_commit_index<O, V>(t: Trace<O, V>, k: int)
    requires 0 <= k < t.len(),
    ensures commit_position_matches_section_commit_index(t, k),
{
    let c = t[k].0;
    let s = cpu_steps(t, c);
    let m = cpu_index(t, k);
    let a = section_start_flat(s, m);
    let e = section_end_flat(s, a);
    let sec = s.subrange(a, e);
    step_implies_cpu_steps_entry_at_cpu_index(t, k);
    section_start_flat_implies_bounds_and_no_boundary_before(s, m);
    section_end_flat_implies_bounds_and_no_boundary_inside(s, a);
    no_boundary_before_implies_section_start_flat_constant(s, a, e);
    section_bounds_implies_sections_entry(s, a, e);
    commit_index_from_implies_bounds(sec, 0);
    section_start_from_implies_cpu_index_eq_section_start_flat(t, c, k - 1, k);
    let g = section_start(t, k);
    step_implies_cpu_steps_entry_at_cpu_index(t, g);
    if !(mover(t[g].1) is NonMover || mover(t[g].1) is Left || t[g].1 is Boundary) {
        if a == e - 1 {
            assert(t =~= t.take(g + 1) + t.skip(g + 1));
            trace_concat_implies_cpu_steps_concat(t.take(g + 1), t.skip(g + 1));
            no_cpu_step_from_implies_commit_position_from_eq_last(t, c, g + 1, g);
        } else {
            commit_position_from_implies_cpu_index_eq_commit_index_from(t, c, g + 1, g, a, e);
        }
    }
    cpu_index_implies_global_index_inverse(t, commit_position(t, k));
}

pub proof fn trace_implies_commit_positions_match_section_commit_indices<O, V>(t: Trace<O, V>, n: int)
    requires 0 <= n <= t.len(),
    ensures forall|k: int| #![trigger commit_position(t, k)] #![trigger commit_position_matches_section_commit_index(t, k)] 0 <= k < n ==> commit_position_matches_section_commit_index(t, k),
    decreases n,
{
    if n > 0 {
        trace_implies_commit_positions_match_section_commit_indices(t, n - 1);
        step_implies_commit_position_matches_section_commit_index(t, n - 1);
    }
}

pub proof fn well_phased_implies_pre_commit_step_right_or_both<O, V>(t: Trace<O, V>, i: int)
    requires 0 <= i < t.len(), well_phased(t, t[i].0), i < commit_position(t, i),
    ensures mover(t[i].1) is Right || mover(t[i].1) is Both,
{
    let s = cpu_steps(t, t[i].0);
    let m = cpu_index(t, i);
    let a = section_start_flat(s, m);
    let sec = s.subrange(a, section_end_flat(s, a));
    step_implies_commit_position_matches_section_commit_index(t, i);
    step_implies_cpu_steps_entry_at_cpu_index(t, i);
    earlier_step_of_same_cpu_implies_cpu_index_lt(t, i, commit_position(t, i));
    assert(section_well_phased(sec));
    assert(sec[m - a] == t[i].1);
}

pub proof fn well_phased_implies_post_commit_step_left_or_both<O, V>(t: Trace<O, V>, i: int)
    requires 0 <= i < t.len(), well_phased(t, t[i].0), commit_position(t, i) < i,
    ensures mover(t[i].1) is Left || mover(t[i].1) is Both,
{
    let s = cpu_steps(t, t[i].0);
    let m = cpu_index(t, i);
    let a = section_start_flat(s, m);
    let sec = s.subrange(a, section_end_flat(s, a));
    step_implies_commit_position_matches_section_commit_index(t, i);
    step_implies_cpu_steps_entry_at_cpu_index(t, i);
    earlier_step_of_same_cpu_implies_cpu_index_lt(t, commit_position(t, i), i);
    assert(section_well_phased(sec));
    assert(sec[m - a] == t[i].1);
}

pub proof fn trace_implies_cpu_index_lt_later_steps_of_same_cpu<O, V>(t: Trace<O, V>, j: int, n: int)
    requires 0 <= j < t.len(), 0 <= n <= j,
    ensures forall|i: int| #![trigger cpu_index(t, i)] 0 <= i < n && t[i].0 == t[j].0 ==> cpu_index(t, i) < cpu_index(t, j),
    decreases n,
{
    if n > 0 {
        trace_implies_cpu_index_lt_later_steps_of_same_cpu(t, j, n - 1);
        if t[n - 1].0 == t[j].0 { earlier_step_of_same_cpu_implies_cpu_index_lt(t, n - 1, j); }
    }
}

pub proof fn trace_implies_cpu_index_monotone_forall<O, V>(t: Trace<O, V>, n: int)
    requires 0 <= n <= t.len(),
    ensures forall|i: int, j: int| #![trigger cpu_index(t, i), cpu_index(t, j)] 0 <= i < j < n && t[i].0 == t[j].0 ==> cpu_index(t, i) < cpu_index(t, j),
    decreases n,
{
    if n > 0 {
        trace_implies_cpu_index_monotone_forall(t, n - 1);
        trace_implies_cpu_index_lt_later_steps_of_same_cpu(t, n - 1, n - 1);
    }
}

pub proof fn well_phased_implies_steps_right_before_and_left_after_commit_forall<O, V>(t: Trace<O, V>, n: int)
    requires 0 <= n <= t.len(), forall|cpu: CpuId| well_phased(t, cpu),
    ensures
        forall|i: int| #![trigger commit_position(t, i)] 0 <= i < n ==> {
            &&& i < commit_position(t, i) ==> mover(t[i].1) is Right || mover(t[i].1) is Both
            &&& commit_position(t, i) < i ==> mover(t[i].1) is Left || mover(t[i].1) is Both
        },
    decreases n,
{
    if n > 0 {
        well_phased_implies_steps_right_before_and_left_after_commit_forall(t, n - 1);
        if n - 1 < commit_position(t, n - 1) { well_phased_implies_pre_commit_step_right_or_both(t, n - 1); }
        if commit_position(t, n - 1) < n - 1 { well_phased_implies_post_commit_step_left_or_both(t, n - 1); }
    }
}

/// The three premises of the swap lemmas of `movers.rs` for two steps of two cpus.
pub open spec fn swap_premises<O, V>(s_c: SectionStep<O, V>, s_d: SectionStep<O, V>) -> bool {
    word_steps_disjoint(s_c, s_d) && insert_remove_footprints_disjoint(s_c, s_d) && refusals_kept(s_c, s_d)
}

/// Every pair of steps of two cpus whose sections the serialization reorders satisfies the swap premises.
pub open spec fn inverted_pairs_satisfy_swap_premises<O, V>(t: Trace<O, V>) -> bool {
    forall|i: int, j: int| 0 <= i < j < t.len() && t[i].0 != t[j].0 && #[trigger] commit_position(t, j) < #[trigger] commit_position(t, i) ==>
        word_steps_disjoint(t[i].1, t[j].1) && insert_remove_footprints_disjoint(t[i].1, t[j].1) && refusals_kept(t[i].1, t[j].1)
}

/// A trace whose steps carry the commit position of their original index as a key.
pub type KeyedTrace<O, V> = Seq<(int, (CpuId, SectionStep<O, V>))>;

pub open spec fn keyed<O, V>(t: Trace<O, V>) -> KeyedTrace<O, V> { Seq::new(t.len(), |i: int| (commit_position(t, i), t[i])) }

pub open spec fn unkeyed<O, V>(kt: KeyedTrace<O, V>) -> Trace<O, V> { kt.map_values(|e: (int, (CpuId, SectionStep<O, V>))| e.1) }

pub open spec fn keys<A>(s: Seq<(int, A)>) -> Seq<int> { s.map_values(|e: (int, A)| e.0) }

/// The keys never decrease.
pub open spec fn keyed_serial<A>(s: Seq<(int, A)>) -> bool { forall|i: int, j: int| 0 <= i < j < s.len() ==> #[trigger] s[i].0 <= #[trigger] s[j].0 }

pub open spec fn keyed_inversions<A>(s: Seq<(int, A)>) -> nat { key_inversions(keys(s)) }

pub open spec fn swap_adjacent<A>(s: Seq<A>, i: int) -> Seq<A> { s.update(i, s[i + 1]).update(i + 1, s[i]) }

pub open spec fn pair<A>(x: A, y: A) -> Seq<A> { Seq::empty().push(x).push(y) }

/// `t[i]` and `t[j]` are of one cpu and in one section of that cpu's steps.
pub open spec fn same_section_flat<O, V>(t: Trace<O, V>, i: int, j: int) -> bool {
    t[i].0 == t[j].0 && section_start_flat(cpu_steps(t, t[i].0), cpu_index(t, i)) == section_start_flat(cpu_steps(t, t[i].0), cpu_index(t, j))
}

/// Every inverted pair is of two cpus, satisfies the swap premises, and has a right or both mover first or a left or both
/// mover second.
#[verifier::opaque]
pub open spec fn inverted_keyed_pairs_swappable<O, V>(kt: KeyedTrace<O, V>) -> bool {
    forall|i: int, j: int| #![trigger kt[i], kt[j]] 0 <= i < j < kt.len() && kt[j].0 < kt[i].0 ==> {
        &&& kt[i].1.0 != kt[j].1.0
        &&& swap_premises(kt[i].1.1, kt[j].1.1)
        &&& mover(kt[i].1.1) is Right || mover(kt[i].1.1) is Both || mover(kt[j].1.1) is Left || mover(kt[j].1.1) is Both
    }
}

/// Two keys are equal exactly when their steps are of one cpu and in one section.
#[verifier::opaque]
pub open spec fn keys_identify_sections<O, V>(kt: KeyedTrace<O, V>) -> bool {
    forall|i: int, j: int| #![trigger kt[i], kt[j]] 0 <= i < kt.len() && 0 <= j < kt.len() ==> (kt[i].0 == kt[j].0 <==> same_section_flat(unkeyed(kt), i, j))
}

/// The keyed trace `kt` is a valid reordering of `t` that every cpu observes alike, ends in the same state, keeps every
/// inverted pair swappable, and keys the sections.
#[verifier::opaque]
pub open spec fn keyed_trace_reduces<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>, kt: KeyedTrace<O, V>) -> bool {
    &&& trace_valid(st0, unkeyed(kt))
    &&& forall|c: CpuId| #[trigger] cpu_observations(st0, unkeyed(kt), c) == cpu_observations(st0, t, c)
    &&& trace_states(st0, unkeyed(kt)).last() == trace_states(st0, t).last()
    &&& inverted_keyed_pairs_swappable(kt)
    &&& keys_identify_sections(kt)
}

pub proof fn swappable_adjacent_pair_implies_swap_valid_and_equivalent<O: CoveredBy, V>(
    st0: SectionState<O, V>, p: Trace<O, V>, a: (CpuId, SectionStep<O, V>), b: (CpuId, SectionStep<O, V>), r: Trace<O, V>,
)
    requires
        hierarchy_wf(st0), trace_valid(st0, p + (pair(a, b) + r)), a.0 != b.0, swap_premises(a.1, b.1),
        mover(a.1) is Right || mover(a.1) is Both || mover(b.1) is Left || mover(b.1) is Both,
    ensures
        trace_valid(st0, p + (pair(b, a) + r)),
        forall|c: CpuId| #[trigger] cpu_observations(st0, p + (pair(b, a) + r), c) == cpu_observations(st0, p + (pair(a, b) + r), c),
        trace_states(st0, p + (pair(b, a) + r)).last() == trace_states(st0, p + (pair(a, b) + r)).last(),
{
    let sp = trace_states(st0, p).last();
    assert(seq![a].drop_last() =~= Seq::<(CpuId, SectionStep<O, V>)>::empty());
    assert(seq![b].drop_last() =~= Seq::<(CpuId, SectionStep<O, V>)>::empty());
    assert(trace_states(sp, Seq::<(CpuId, SectionStep<O, V>)>::empty()).last() == sp);
    trace_concat_implies_trace_valid_iff(st0, p, pair(a, b) + r);
    trace_concat_implies_trace_valid_iff(sp, pair(a, b), r);
    trace_states_implies_len_first_and_steps(sp, pair(a, b));
    trace_states_implies_len_first_and_steps(sp, pair(b, a));
    trace_valid_and_hierarchy_wf_implies_hierarchy_wf_at_states_before(st0, p, p.len() as int + 1);
    trace_states_implies_len_first_and_steps(st0, p);
    if mover(a.1) is Right || mover(a.1) is Both {
        right_mover_then_other_cpu_step_implies_swap_equivalent(sp, a.0, a.1, b.0, b.1);
    } else {
        other_cpu_step_then_left_mover_implies_swap_equivalent(sp, a.0, a.1, b.0, b.1);
    }
    trace_concat_implies_cpu_observations_concat(st0, p, pair(a, b) + r);
    trace_concat_implies_cpu_observations_concat(st0, p, pair(b, a) + r);
    trace_concat_implies_cpu_observations_concat(sp, pair(a, b), r);
    trace_concat_implies_cpu_observations_concat(sp, pair(b, a), r);
    assert(forall|c: CpuId| #![trigger cpu_observations(sp, pair(b, a), c)] #![trigger cpu_observations(sp, pair(a, b), c)]
        cpu_observations(sp, pair(b, a), c) == cpu_observations(sp, pair(a, b), c)) by { reveal_with_fuel(cpu_observations, 3); };
    trace_concat_implies_trace_states_concat(st0, p, pair(a, b) + r);
    trace_concat_implies_trace_states_concat(st0, p, pair(b, a) + r);
    trace_concat_implies_trace_states_concat(sp, pair(a, b), r);
    trace_concat_implies_trace_states_concat(sp, pair(b, a), r);
}

pub proof fn adjacent_pair_of_two_cpus_implies_cpu_steps_swap_eq<O, V>(a: (CpuId, SectionStep<O, V>), b: (CpuId, SectionStep<O, V>))
    requires a.0 != b.0,
    ensures forall|c: CpuId| #![trigger cpu_steps(pair(b, a), c)] #![trigger cpu_steps(pair(a, b), c)] cpu_steps(pair(b, a), c) == cpu_steps(pair(a, b), c),
{
    assert(forall|c: CpuId| #![trigger cpu_steps(pair(b, a), c)] #![trigger cpu_steps(pair(a, b), c)]
        cpu_steps(pair(b, a), c) == cpu_steps(pair(a, b), c)) by { reveal_with_fuel(cpu_steps, 3); };
}

pub proof fn adjacent_swap_implies_cpu_steps_eq<O, V>(t: Trace<O, V>, i: int)
    requires 0 <= i, i + 1 < t.len(), t[i].0 != t[i + 1].0,
    ensures forall|c: CpuId| #![trigger cpu_steps(swap_adjacent(t, i), c)] #![trigger cpu_steps(t, c)] cpu_steps(swap_adjacent(t, i), c) == cpu_steps(t, c),
{
    let t2 = swap_adjacent(t, i);
    assert(t2 =~= t.take(i) + (pair(t[i + 1], t[i]) + t.skip(i + 2)));
    assert(t =~= t.take(i) + (pair(t[i], t[i + 1]) + t.skip(i + 2)));
    adjacent_pair_of_two_cpus_implies_cpu_steps_swap_eq(t[i], t[i + 1]);
    trace_concat_implies_cpu_steps_concat(t.take(i), pair(t[i + 1], t[i]) + t.skip(i + 2));
    trace_concat_implies_cpu_steps_concat(t.take(i), pair(t[i], t[i + 1]) + t.skip(i + 2));
    trace_concat_implies_cpu_steps_concat(pair(t[i + 1], t[i]), t.skip(i + 2));
    trace_concat_implies_cpu_steps_concat(pair(t[i], t[i + 1]), t.skip(i + 2));
}

pub proof fn adjacent_swap_implies_cpu_index_mapped_at<O, V>(t: Trace<O, V>, i: int, k: int)
    requires 0 <= i, i + 1 < t.len(), t[i].0 != t[i + 1].0, 0 <= k < t.len(),
    ensures
        k < i ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, k),
        k == i ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, i + 1),
        k == i + 1 ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, i),
        k > i + 1 ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, k),
{
    let t2 = swap_adjacent(t, i);
    if k <= i {
        assert(t2.take(k) =~= t.take(k));
        step_implies_cpu_steps_entry_at_cpu_index(t, i);
    } else if k == i + 1 {
        assert(t2.take(i) =~= t.take(i));
        step_implies_cpu_steps_entry_at_cpu_index(t2, i);
    } else {
        assert(t2.take(k) =~= t.take(i) + (pair(t[i + 1], t[i]) + t.subrange(i + 2, k)));
        assert(t.take(k) =~= t.take(i) + (pair(t[i], t[i + 1]) + t.subrange(i + 2, k)));
        adjacent_pair_of_two_cpus_implies_cpu_steps_swap_eq(t[i], t[i + 1]);
        trace_concat_implies_cpu_steps_concat(t.take(i), pair(t[i + 1], t[i]) + t.subrange(i + 2, k));
        trace_concat_implies_cpu_steps_concat(t.take(i), pair(t[i], t[i + 1]) + t.subrange(i + 2, k));
        trace_concat_implies_cpu_steps_concat(pair(t[i + 1], t[i]), t.subrange(i + 2, k));
        trace_concat_implies_cpu_steps_concat(pair(t[i], t[i + 1]), t.subrange(i + 2, k));
    }
}

pub proof fn adjacent_swap_implies_cpu_index_mapped_forall<O, V>(t: Trace<O, V>, i: int, n: int)
    requires 0 <= i, i + 1 < t.len(), t[i].0 != t[i + 1].0, 0 <= n <= t.len(),
    ensures
        forall|k: int| #![trigger cpu_index(swap_adjacent(t, i), k)] 0 <= k < n ==> {
            &&& k < i ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, k)
            &&& k == i ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, i + 1)
            &&& k == i + 1 ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, i)
            &&& k > i + 1 ==> cpu_index(swap_adjacent(t, i), k) == cpu_index(t, k)
        },
    decreases n,
{
    if n > 0 {
        adjacent_swap_implies_cpu_index_mapped_forall(t, i, n - 1);
        adjacent_swap_implies_cpu_index_mapped_at(t, i, n - 1);
    }
}

pub proof fn adjacent_inverted_pair_implies_swap_valid_and_equivalent<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>, kt: KeyedTrace<O, V>, i: int)
    requires hierarchy_wf(st0), keyed_trace_reduces(st0, t, kt), 0 <= i, i + 1 < kt.len(), kt[i + 1].0 < kt[i].0,
    ensures keyed_trace_reduces(st0, t, swap_adjacent(kt, i)), keyed_inversions(swap_adjacent(kt, i)) + 1 == keyed_inversions(kt),
{
    let t1 = unkeyed(kt);
    let kt2 = swap_adjacent(kt, i);
    let t2 = unkeyed(kt2);
    let p = t1.take(i);
    let r = t1.skip(i + 2);
    let a = kt[i].1;
    let b = kt[i + 1].1;
    reveal(keyed_trace_reduces);
    assert(t1 =~= p + (pair(a, b) + r));
    assert(t2 =~= p + (pair(b, a) + r));
    assert(t2 =~= swap_adjacent(t1, i));
    assert(a.0 != b.0 && swap_premises(a.1, b.1) && (mover(a.1) is Right || mover(a.1) is Both || mover(b.1) is Left || mover(b.1) is Both)) by {
        reveal(inverted_keyed_pairs_swappable);
    };
    swappable_adjacent_pair_implies_swap_valid_and_equivalent(st0, p, a, b, r);
    assert(inverted_keyed_pairs_swappable(kt2)) by { reveal(inverted_keyed_pairs_swappable); };
    assert(keys_identify_sections(kt2)) by {
        reveal(keys_identify_sections);
        adjacent_swap_implies_cpu_steps_eq(t1, i);
        adjacent_swap_implies_cpu_index_mapped_forall(t1, i, t1.len() as int);
    };
    assert(keys(kt2) =~= swap_adjacent(keys(kt), i));
    adjacent_inverted_swap_implies_key_inversions_minus_one(keys(kt), i);
}

pub proof fn keyed_serial_implies_insert_by_key_keyed_serial<A>(s: Seq<(int, A)>, x: (int, A))
    requires keyed_serial(s),
    ensures
        keyed_serial(insert_by_key(s, x)),
        insert_by_key(s, x).len() == s.len() + 1,
        forall|k: int| 0 <= k < insert_by_key(s, x).len() ==> #[trigger] insert_by_key(s, x)[k].0 <= x.0 || s.len() > 0 && insert_by_key(s, x)[k].0 <= s.last().0,
    decreases s.len(),
{
    if s.len() > 0 && !(s.last().0 <= x.0) { keyed_serial_implies_insert_by_key_keyed_serial(s.drop_last(), x); }
}

pub proof fn sort_by_key_implies_keyed_serial<A>(s: Seq<(int, A)>)
    ensures keyed_serial(sort_by_key(s)), sort_by_key(s).len() == s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        sort_by_key_implies_keyed_serial(s.drop_last());
        keyed_serial_implies_insert_by_key_keyed_serial(sort_by_key(s.drop_last()), s.last());
    }
}

pub proof fn keyed_serial_prefix_implies_insert_by_key_reduces<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>, s: KeyedTrace<O, V>, x: (int, (CpuId, SectionStep<O, V>)), q: KeyedTrace<O, V>)
    requires hierarchy_wf(st0), keyed_serial(s), keyed_trace_reduces(st0, t, s + (seq![x] + q)),
    ensures keyed_trace_reduces(st0, t, insert_by_key(s, x) + q),
    decreases s.len(),
{
    if s.len() == 0 || s.last().0 <= x.0 {
        assert(insert_by_key(s, x) + q =~= s + (seq![x] + q));
    } else {
        let kt = s + (seq![x] + q);
        assert(swap_adjacent(kt, s.len() - 1) =~= s.drop_last() + (seq![x] + (seq![s.last()] + q)));
        adjacent_inverted_pair_implies_swap_valid_and_equivalent(st0, t, kt, s.len() - 1);
        keyed_serial_prefix_implies_insert_by_key_reduces(st0, t, s.drop_last(), x, seq![s.last()] + q);
        assert(insert_by_key(s, x) + q =~= insert_by_key(s.drop_last(), x) + (seq![s.last()] + q));
    }
}

pub proof fn keyed_trace_reduces_implies_sort_by_key_prefix_reduces<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>, s: KeyedTrace<O, V>, q: KeyedTrace<O, V>)
    requires hierarchy_wf(st0), keyed_trace_reduces(st0, t, s + q),
    ensures keyed_trace_reduces(st0, t, sort_by_key(s) + q),
    decreases s.len(),
{
    if s.len() > 0 {
        assert(s + q =~= s.drop_last() + (seq![s.last()] + q));
        keyed_trace_reduces_implies_sort_by_key_prefix_reduces(st0, t, s.drop_last(), seq![s.last()] + q);
        sort_by_key_implies_keyed_serial(s.drop_last());
        keyed_serial_prefix_implies_insert_by_key_reduces(st0, t, sort_by_key(s.drop_last()), s.last(), q);
    }
}

pub proof fn earlier_step_of_same_cpu_implies_commit_position_le<O, V>(t: Trace<O, V>, i: int, j: int)
    requires 0 <= i < j < t.len(), t[i].0 == t[j].0,
    ensures commit_position(t, i) <= commit_position(t, j),
{
    let s = cpu_steps(t, t[i].0);
    let a_i = section_start_flat(s, cpu_index(t, i));
    let a_j = section_start_flat(s, cpu_index(t, j));
    step_implies_commit_position_matches_section_commit_index(t, i);
    step_implies_commit_position_matches_section_commit_index(t, j);
    earlier_step_of_same_cpu_implies_cpu_index_lt(t, i, j);
    if a_i < a_j && commit_position(t, j) < commit_position(t, i) { earlier_step_of_same_cpu_implies_cpu_index_lt(t, commit_position(t, j), commit_position(t, i)); }
}

pub proof fn trace_implies_commit_position_le_later_steps_of_same_cpu<O, V>(t: Trace<O, V>, j: int, n: int)
    requires 0 <= j < t.len(), 0 <= n <= j,
    ensures forall|i: int| #![trigger commit_position(t, i)] 0 <= i < n && t[i].0 == t[j].0 ==> commit_position(t, i) <= commit_position(t, j),
    decreases n,
{
    if n > 0 {
        trace_implies_commit_position_le_later_steps_of_same_cpu(t, j, n - 1);
        if t[n - 1].0 == t[j].0 { earlier_step_of_same_cpu_implies_commit_position_le(t, n - 1, j); }
    }
}

pub proof fn trace_implies_commit_positions_of_same_cpu_monotone_forall<O, V>(t: Trace<O, V>, n: int)
    requires 0 <= n <= t.len(),
    ensures forall|i: int, j: int| #![trigger commit_position(t, i), commit_position(t, j)] 0 <= i < j < n && t[i].0 == t[j].0 ==> commit_position(t, i) <= commit_position(t, j),
    decreases n,
{
    if n > 0 {
        trace_implies_commit_positions_of_same_cpu_monotone_forall(t, n - 1);
        trace_implies_commit_position_le_later_steps_of_same_cpu(t, n - 1, n - 1);
    }
}

pub proof fn well_phased_valid_trace_implies_keyed_trace_reduces<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>)
    requires trace_valid(st0, t), forall|cpu: CpuId| well_phased(t, cpu), inverted_pairs_satisfy_swap_premises(t),
    ensures keyed_trace_reduces(st0, t, keyed(t)),
{
    let kt = keyed(t);
    assert(unkeyed(kt) =~= t);
    assert(inverted_keyed_pairs_swappable(kt)) by {
        reveal(inverted_keyed_pairs_swappable);
        well_phased_implies_steps_right_before_and_left_after_commit_forall(t, t.len() as int);
        trace_implies_commit_positions_of_same_cpu_monotone_forall(t, t.len() as int);
    };
    assert(keys_identify_sections(kt)) by {
        reveal(keys_identify_sections);
        trace_implies_commit_positions_match_section_commit_indices(t, t.len() as int);
    };
    assert(keyed_trace_reduces(st0, t, kt)) by { reveal(keyed_trace_reduces); };
}

pub proof fn keyed_serial_and_keys_identify_sections_implies_commit_position_le<O, V>(kt: KeyedTrace<O, V>, i: int, j: int)
    requires keyed_serial(kt), keys_identify_sections(kt), 0 <= i < j < kt.len(),
    ensures commit_position(unkeyed(kt), i) <= commit_position(unkeyed(kt), j),
{
    let t = unkeyed(kt);
    let cp_i = commit_position(t, i);
    let cp_j = commit_position(t, j);
    step_implies_commit_position_matches_section_commit_index(t, i);
    step_implies_commit_position_matches_section_commit_index(t, j);
    reveal(keys_identify_sections);
    if kt[i].0 == kt[j].0 { assert(same_section_flat(t, i, j)); }
}

pub proof fn keyed_serial_and_keys_identify_sections_implies_commit_position_le_later<O, V>(kt: KeyedTrace<O, V>, j: int, n: int)
    requires keyed_serial(kt), keys_identify_sections(kt), 0 <= j < kt.len(), 0 <= n <= j,
    ensures forall|i: int| #![trigger commit_position(unkeyed(kt), i)] 0 <= i < n ==> commit_position(unkeyed(kt), i) <= commit_position(unkeyed(kt), j),
    decreases n,
{
    if n > 0 {
        keyed_serial_and_keys_identify_sections_implies_commit_position_le_later(kt, j, n - 1);
        keyed_serial_and_keys_identify_sections_implies_commit_position_le(kt, n - 1, j);
    }
}

pub proof fn keyed_serial_and_keys_identify_sections_implies_serial_below<O, V>(kt: KeyedTrace<O, V>, n: int)
    requires keyed_serial(kt), keys_identify_sections(kt), 0 <= n <= kt.len(),
    ensures forall|i: int, j: int| 0 <= i < j < n ==> #[trigger] commit_position(unkeyed(kt), i) <= #[trigger] commit_position(unkeyed(kt), j),
    decreases n,
{
    if n > 0 {
        keyed_serial_and_keys_identify_sections_implies_serial_below(kt, n - 1);
        keyed_serial_and_keys_identify_sections_implies_commit_position_le_later(kt, n - 1, n - 1);
    }
}

pub proof fn keyed_serial_and_keys_identify_sections_implies_serial<O, V>(kt: KeyedTrace<O, V>)
    requires keyed_serial(kt), keys_identify_sections(kt),
    ensures serial(unkeyed(kt)),
{
    keyed_serial_and_keys_identify_sections_implies_serial_below(kt, kt.len() as int);
}

pub proof fn well_phased_valid_trace_implies_serialization_valid_serial_and_equivalent<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>)
    requires trace_valid(st0, t), hierarchy_wf(st0), forall|cpu: CpuId| well_phased(t, cpu), inverted_pairs_satisfy_swap_premises(t),
    ensures
        trace_valid(st0, serialize(t)),
        serial(serialize(t)),
        traces_equivalent(st0, t, serialize(t)),
        trace_states(st0, t).last() == trace_states(st0, serialize(t)).last(),
{
    let kt = keyed(t);
    let sorted = sort_by_key(kt);
    well_phased_valid_trace_implies_keyed_trace_reduces(st0, t);
    keyed_trace_reduces_implies_sort_by_key_prefix_reduces(st0, t, kt, Seq::empty());
    sort_by_key_implies_keyed_serial(kt);
    reveal(keyed_trace_reduces);
    keyed_serial_and_keys_identify_sections_implies_serial(sorted);
}

pub proof fn push_implies_key_inversions_eq(s: Seq<int>, x: int)
    ensures key_inversions(s.push(x)) == key_inversions(s) + s.filter(|k: int| k > x).len(),
{
    assert(s.push(x).drop_last() =~= s);
}

pub proof fn adjacent_swap_implies_filter_len_eq<A>(s: Seq<A>, i: int, f: spec_fn(A) -> bool)
    requires 0 <= i, i + 1 < s.len(),
    ensures swap_adjacent(s, i).filter(f).len() == s.filter(f).len(),
{
    broadcast use {Seq::lemma_filter_push, Seq::lemma_filter_len, Seq::filter_distributes_over_add};
    assert(s =~= s.take(i) + (pair(s[i], s[i + 1]) + s.skip(i + 2)));
    assert(swap_adjacent(s, i) =~= s.take(i) + (pair(s[i + 1], s[i]) + s.skip(i + 2)));
}

pub proof fn adjacent_inverted_swap_implies_key_inversions_minus_one(ks: Seq<int>, i: int)
    requires 0 <= i, i + 1 < ks.len(), ks[i + 1] < ks[i],
    ensures key_inversions(swap_adjacent(ks, i)) + 1 == key_inversions(ks),
    decreases ks.len(),
{
    broadcast use {Seq::lemma_filter_push, Seq::lemma_filter_len};
    let sw = swap_adjacent(ks, i);
    if i + 2 < ks.len() {
        assert(sw =~= swap_adjacent(ks.drop_last(), i).push(ks.last()));
        adjacent_inverted_swap_implies_key_inversions_minus_one(ks.drop_last(), i);
        push_implies_key_inversions_eq(swap_adjacent(ks.drop_last(), i), ks.last());
        adjacent_swap_implies_filter_len_eq(ks.drop_last(), i, |k: int| k > ks.last());
    } else {
        let pfx = ks.take(i);
        assert(ks =~= pfx.push(ks[i]).push(ks[i + 1]));
        assert(sw =~= pfx.push(ks[i + 1]).push(ks[i]));
        push_implies_key_inversions_eq(pfx.push(ks[i]), ks[i + 1]);
        push_implies_key_inversions_eq(pfx, ks[i]);
        push_implies_key_inversions_eq(pfx.push(ks[i + 1]), ks[i]);
        push_implies_key_inversions_eq(pfx, ks[i + 1]);
    }
}

pub proof fn other_cpu_step_implies_held_cell_value_unchanged<O: CoveredBy, V>(st: SectionState<O, V>, cpu: CpuId, obj: O, d: CpuId, s: SectionStep<O, V>)
    requires hierarchy_wf(st), step_enabled(st, d, s), d != cpu, held_by(st, obj, cpu),
    ensures
        held_by(step_apply(st, d, s), obj, cpu),
        step_apply(st, d, s).objs[obj].value == st.objs[obj].value,
        write_held_by(st, obj, cpu) ==> step_apply(st, d, s).objs[obj] == st.objs[obj],
{
}

pub proof fn serial_valid_trace_implies_held_cells_unchanged_across_other_sections<O: CoveredBy, V>(st0: SectionState<O, V>, t: Trace<O, V>, cpu: CpuId, i: int, j: int, obj: O)
    requires
        hierarchy_wf(st0), trace_valid(st0, t), 0 <= i <= j <= t.len(), held_by(trace_states(st0, t)[i], obj, cpu),
        forall|k: int| #![trigger t[k]] i <= k < j ==> t[k].0 != cpu,
    ensures
        held_by(trace_states(st0, t)[j], obj, cpu),
        trace_states(st0, t)[j].objs[obj].value == trace_states(st0, t)[i].objs[obj].value,
        write_held_by(trace_states(st0, t)[i], obj, cpu) ==> trace_states(st0, t)[j].objs[obj] == trace_states(st0, t)[i].objs[obj],
    decreases j - i,
{
    trace_states_implies_len_first_and_steps(st0, t);
    if i < j {
        serial_valid_trace_implies_held_cells_unchanged_across_other_sections(st0, t, cpu, i, j - 1, obj);
        trace_valid_and_hierarchy_wf_implies_hierarchy_wf_at_states_before(st0, t, j);
        other_cpu_step_implies_held_cell_value_unchanged(trace_states(st0, t)[j - 1], cpu, obj, t[j - 1].0, t[j - 1].1);
    }
}

/// `[lo, hi)` is a maximal range of steps with one commit position: in a serial trace, one section.
pub open spec fn section_range<O, V>(t: Trace<O, V>, lo: int, hi: int) -> bool {
    &&& 0 <= lo < hi <= t.len()
    &&& lo == 0 || commit_position(t, lo - 1) != commit_position(t, lo)
    &&& hi == t.len() || commit_position(t, hi - 1) != commit_position(t, hi)
    &&& forall|k: int| lo <= k < hi ==> #[trigger] commit_position(t, k) == commit_position(t, lo)
}

/// `k` starts a maximal range of steps with one commit position.
pub open spec fn section_range_start<O, V>(t: Trace<O, V>, k: int) -> bool {
    0 <= k < t.len() && (k == 0 || commit_position(t, k - 1) != commit_position(t, k))
}

/// The start of the maximal range of one commit position that `k` belongs to.
pub open spec fn section_range_start_of<O, V>(t: Trace<O, V>, k: int) -> int decreases k {
    if k <= 0 || commit_position(t, k - 1) != commit_position(t, k) { k } else { section_range_start_of(t, k - 1) }
}

pub proof fn step_implies_section_range_start_of_bounds_and_constant<O, V>(t: Trace<O, V>, k: int)
    requires 0 <= k < t.len(),
    ensures
        section_range_start(t, section_range_start_of(t, k)), section_range_start_of(t, k) <= k,
        forall|q: int| section_range_start_of(t, k) <= q <= k ==> #[trigger] commit_position(t, q) == commit_position(t, section_range_start_of(t, k)),
    decreases k,
{
    if !(k <= 0 || commit_position(t, k - 1) != commit_position(t, k)) { step_implies_section_range_start_of_bounds_and_constant(t, k - 1); }
}

pub proof fn every_section_preserves_implies_holds_at_section_starts_below<O, V>(st0: SectionState<O, V>, t: Trace<O, V>, p: spec_fn(SectionState<O, V>) -> bool, n: int)
    requires
        p(st0), 0 <= n <= t.len(),
        forall|lo: int, hi: int| #[trigger] section_range(t, lo, hi) && p(trace_states(st0, t)[lo]) ==> p(trace_states(st0, t)[hi]),
    ensures forall|k: int| #![trigger section_range_start(t, k)] 0 <= k < n && section_range_start(t, k) ==> p(trace_states(st0, t)[k]),
    decreases n,
{
    trace_states_implies_len_first_and_steps(st0, t);
    if n > 1 {
        every_section_preserves_implies_holds_at_section_starts_below(st0, t, p, n - 1);
        step_implies_section_range_start_of_bounds_and_constant(t, n - 2);
        if section_range_start(t, n - 1) { assert(section_range(t, section_range_start_of(t, n - 2), n - 1)); }
    }
}

pub proof fn every_section_preserves_implies_holds_at_every_section_start<O, V>(st0: SectionState<O, V>, t: Trace<O, V>, p: spec_fn(SectionState<O, V>) -> bool)
    requires p(st0), forall|lo: int, hi: int| #[trigger] section_range(t, lo, hi) && p(trace_states(st0, t)[lo]) ==> p(trace_states(st0, t)[hi]),
    ensures forall|k: int| #[trigger] section_range_start(t, k) ==> p(trace_states(st0, t)[k]), p(trace_states(st0, t).last()),
{
    trace_states_implies_len_first_and_steps(st0, t);
    every_section_preserves_implies_holds_at_section_starts_below(st0, t, p, t.len() as int);
    if t.len() > 0 {
        step_implies_section_range_start_of_bounds_and_constant(t, t.len() - 1);
        assert(section_range(t, section_range_start_of(t, t.len() - 1), t.len() as int));
    }
}
}
