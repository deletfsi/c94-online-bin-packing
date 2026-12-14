module
public import Connection
public import VerifiedChart

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced
set_option autoImplicit false
set_option maxHeartbeats 3000000
-- A certificate for the specified algorithm, with all quantifiers over real items.
def GlobalStatement : Prop :=
  (∀ I x, NoReloc (c94.packing I) (c94.packing (I ++ [x])) x) ∧
  (∀ I, IsPacking I (c94.packing I)) ∧
  (∀ I, (c94.cost I : ℝ) ≤ (1569206000001 : ℝ) / 1000000000000 * OPT I + 12351) ∧
  c94.asymptoticRatio ≤ (((1569206000001:ℝ)/1000000000000 : ℝ) : EReal) ∧
  Constant94a.C94 ≤ (((1569206000001:ℝ)/1000000000000 : ℝ) : EReal)
theorem conclude (h : Coverage packets) : GlobalStatement := by
  obtain ⟨feas,cost,hc⟩ := conditional_outward h
  refine ⟨?_,feas,cost,c94.asymptoticRatio_le_of_additive cost,hc⟩
  intro I x
  unfold Constant94a.OnlineAlg.packing
  rw [Constant94a.OnlineAlg.run_append_single]
  exact c94.noReloc _ _ (c94.inv_run I)
end C94.Temporal.Speed
