module
-- WU. V6-C. Unconditional global statement for the new rational cover.
public import SharpTransfer
public import Finish

@[expose] public section

namespace C94.Temporal.Refinement
open C94.Cert Reduced
set_option maxHeartbeats 2200000
set_option autoImplicit false

/-- One online transition, arbitrary finite real inputs, and both limiting claims. -/
def Statement6C : Prop :=
  (∀ I x, NoReloc (c94.packing I) (c94.packing (I ++ [x])) x) ∧
  (∀ I, IsPacking I (c94.packing I)) ∧
  (∀ I, (c94.cost I : ℝ) ≤ (1569206000001:ℝ) / 1000000000000 * OPT I + 7919) ∧
  c94.asymptoticRatio ≤ (((1569206000001:ℝ)/1000000000000:ℝ):EReal) ∧
  Constant94a.C94 ≤ (((1569206000001:ℝ)/1000000000000:ℝ):EReal)

theorem combine (h : Coverage packets) : Statement6C := by
  obtain ⟨feasible,additive,asymptotic⟩ := from_coverage_sharp all_passed h
  refine ⟨?_,feasible,additive,asymptotic,le_trans (iInf₂_le c94 c94_feasible) asymptotic⟩
  intro I x
  unfold Constant94a.OnlineAlg.packing
  rw [Constant94a.OnlineAlg.run_append_single]
  exact c94.noReloc _ _ (c94.inv_run I)


theorem global6C : Statement6C := combine C94.Temporal.Speed.coverage_proved

theorem additive (I : List Item) :
    (c94.cost I : ℝ) ≤ (1569206000001:ℝ) / 1000000000000 * OPT I + 7919 :=
  global6C.2.2.1 I

theorem below_old_obstruction :
    (1569206000001:ℝ) / 1000000000000 < (1569248922635897919:ℝ) / 1000000000000000000 := by
  norm_num

end C94.Temporal.Refinement
#print C94.Temporal.Refinement.Statement6C
#print axioms C94.Temporal.Refinement.global6C
#print axioms C94.Temporal.Refinement.additive
#print axioms C94.Temporal.Refinement.below_old_obstruction
#print axioms C94.Temporal.Refinement.prices
#print axioms C94.Temporal.Refinement.from_coverage_sharp
#print axioms C94.Temporal.Speed.coverage_proved
