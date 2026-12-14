module
-- No runtime result is imported as a proof.
public import C94.ReducedResult
public import C94.EvalSound

@[expose] public section

namespace C94.Temporal.Eval
open C94.Cert Num Reduced

def compareAll : Bool := pairs records.flat packets
theorem conditional_bound (hc : compareAll = true) :
    (∀ I, IsPacking I (c94.packing I)) ∧
    c94.AdditiveBound ((1569455043498:ℝ)/1000000000000) 12350 ∧
    Constant94a.C94 ≤ (((1569455043498:ℝ)/1000000000000 : ℝ) : EReal) :=
  conditional_outward (coverage hc)

theorem conditional_below (hc : compareAll = true) :
    Constant94a.C94 < ((157/100:ℝ) : EReal) :=
  lt_of_le_of_lt (conditional_bound hc).2.2 (EReal.coe_lt_coe_iff.mpr outward.2)
end C94.Temporal.Eval
