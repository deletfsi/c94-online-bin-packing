module

public import Results6

@[expose] public section
namespace WU6
open Constant94a

/-- An irrevocable online algorithm meeting the finite and asymptotic bounds,
and the resulting upper bound on the optimal asymptotic competitive ratio. -/
theorem online_packing_bound :
    (∃ A : OnlineAlg, A.Feasible ∧
      (∀ I x, NoReloc (A.packing I) (A.packing (I ++ [x])) x) ∧
      (∀ I, IsPacking I (A.packing I)) ∧
      (∀ I, (A.cost I : ℝ) ≤ (1569206000001 : ℝ) / 1000000000000 * OPT I + 7919) ∧
      A.asymptoticRatio ≤ (((1569206000001 : ℝ) / 1000000000000 : ℝ) : EReal)) ∧
    Constant94a.C94 ≤ (((1569206000001 : ℝ) / 1000000000000 : ℝ) : EReal) := by
  have h := WU6.proved6
  have hc := h.2.1
  exact ⟨⟨C94.Cert.c94, C94.Cert.c94_feasible,
           hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.2⟩, h.1⟩

end WU6
