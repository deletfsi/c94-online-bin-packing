module
-- WU, v4.1. Exact coefficient and finite guarantee for the published v4 machine.
public import SharpTransfer
public import FineRows

@[expose] public section

namespace C94.Temporal.Refinement
open C94.Cert Reduced
set_option maxHeartbeats 2200000
set_option autoImplicit false

/-- One online transition, arbitrary finite real inputs, and both limiting claims. -/
def Statement41 : Prop :=
  (∀ I x, NoReloc (c94.packing I) (c94.packing (I ++ [x])) x) ∧
  (∀ I, IsPacking I (c94.packing I)) ∧
  (∀ I, (c94.cost I : ℝ) ≤ (1569455043497823049:ℝ) / 1000000000000000000 * OPT I + 8778) ∧
  c94.asymptoticRatio ≤ (((1569455043497823049:ℝ)/1000000000000000000:ℝ):EReal) ∧
  Constant94a.C94 ≤ (((1569455043497823049:ℝ)/1000000000000000000:ℝ):EReal)

theorem combine (h : Coverage packets) : Statement41 := by
  obtain ⟨feasible,additive,asymptotic⟩ := from_coverage_sharp all_fine h
  refine ⟨?_,feasible,additive,asymptotic,le_trans (iInf₂_le c94 c94_feasible) asymptotic⟩
  intro I x
  unfold Constant94a.OnlineAlg.packing
  rw [Constant94a.OnlineAlg.run_append_single]
  exact c94.noReloc _ _ (c94.inv_run I)

/-- Exact change in the two published affine upper bounds at any nonnegative OPT. -/
theorem bound_difference (n : ℕ) :
    ((1569455043498:ℝ) / 1000000000000 * n + 12350) -
      ((1569455043497823049:ℝ) / 1000000000000000000 * n + 8778) =
      3572 + (176951:ℝ) / 1000000000000000000 * n := by
  ring

theorem fixed_precision :
    (1569455043497:ℝ)/1000000000000 < rate41 ∧
    rate41 < (1569455043498:ℝ)/1000000000000 := by norm_num [rate41]

end C94.Temporal.Refinement
