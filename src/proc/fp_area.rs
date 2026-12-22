use vstd::prelude::*;
use vstd::simple_pptr::*;
use crate::*;

verus! {
/// Permission to a thread's FP save area, sealed: verified code moves it but cannot read or write the area. Valid once the area holds an image that
/// decodes to `value()`.
pub tracked struct FpAreaPerm { tracked perm: PointsTo<[u8; FP_AREA_SZ]>, ghost state: Option<FpState> }

impl FpAreaPerm {
    pub closed spec fn addr(&self) -> usize { self.perm.addr() }
    pub closed spec fn valid(&self) -> bool { self.state is Some && self.perm.is_init() && fp_image_decodes_to(self.perm.value(), self.state->Some_0) }
    pub closed spec fn value(&self) -> FpState { self.state->Some_0 }
}

/// The FP save area of a thread page: the sealed permission to it, parked here for the thread's whole life. It holds no address: the area sits at a
/// fixed offset of the thread page, and only FP paths compute it.
pub struct FpAreaSlot { perm: Tracked<FpAreaPerm> }

impl FpAreaSlot {
    pub closed spec fn addr(&self) -> usize { self.perm.view().addr() }
    pub closed spec fn valid(&self) -> bool { self.perm.view().valid() }
    pub closed spec fn view(&self) -> FpState { self.perm.view().value() }

    pub fn new(perm: Tracked<FpAreaPerm>) -> (ret: Self)
        ensures
            ret.addr() == perm.view().addr(),
            ret.valid() == perm.view().valid(),
            perm.view().valid() ==> ret.view() == perm.view().value(),
    {
        Self { perm }
    }
}
} // verus!
