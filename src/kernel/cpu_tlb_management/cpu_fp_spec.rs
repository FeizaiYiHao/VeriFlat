use vstd::prelude::*;
use crate::*;

verus! {
/// Every cpu's extended registers hold content of this machine's components; a cpu that runs no thread has them disabled; a cpu whose extended
/// registers are disabled holds their initial content, so no FP state of a thread that left the cpu remains on it (LazyFP).
#[verifier::opaque]
pub open spec fn cpu_fp_wf(cpu_fp: Seq<FpState>, cpu_arr: CpuLockedArray) -> bool {
    &&& cpu_fp.len() == NUM_CPUS
    &&& forall|cpu_id: CpuId| #![trigger cpu_fp.spec_index(cpu_id as int)] #![trigger cpu_arr.spec_index(cpu_id).view().view().view()]
        index_valid(NUM_CPUS, cpu_id) ==> {
            let cpu = cpu_arr.spec_index(cpu_id).view().view().view();
            &&& fp_state_wf(cpu_fp.spec_index(cpu_id as int))
            &&& cpu.current_thrd is None ==> !cpu.fp_on
            &&& !cpu.fp_on ==> cpu_fp.spec_index(cpu_id as int) == fp_init_state()
        }
}

/// The extended-register facts of cpu `cpu_id`.
pub proof fn cpu_fp_wf_at(cpu_fp: Seq<FpState>, cpu_arr: CpuLockedArray, cpu_id: CpuId)
    requires
        cpu_fp_wf(cpu_fp, cpu_arr),
        index_valid(NUM_CPUS, cpu_id),
    ensures
        fp_state_wf(cpu_fp.spec_index(cpu_id as int)),
        cpu_arr.spec_index(cpu_id).view().view().view().current_thrd is None ==> !cpu_arr.spec_index(cpu_id).view().view().view().fp_on,
        !cpu_arr.spec_index(cpu_id).view().view().view().fp_on ==> cpu_fp.spec_index(cpu_id as int) == fp_init_state(),
{ reveal(cpu_fp_wf); }
}
