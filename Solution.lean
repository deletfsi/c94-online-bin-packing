module

public import Finish
public import Global41

@[expose] public section
namespace WUTemporal
open Constant94a

/-- The v4 guarantee for deterministic online packing without relocation. -/
theorem packing_v4 :
    (∃ A : OnlineAlg, A.Feasible ∧
      (∀ I x, NoReloc (A.packing I) (A.packing (I ++ [x])) x) ∧
      (∀ I, IsPacking I (A.packing I)) ∧
      (∀ I, (A.cost I : ℝ) ≤ (1569455043498 : ℝ) / 1000000000000 * OPT I + 12350) ∧
      A.asymptoticRatio ≤ (((1569455043498 : ℝ) / 1000000000000 : ℝ) : EReal)) ∧
    Constant94a.C94 ≤ (((1569455043498 : ℝ) / 1000000000000 : ℝ) : EReal) := by
  have h := C94.Temporal.Speed.global_result
  exact ⟨⟨C94.Cert.c94, C94.Cert.c94_feasible,
           h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

/-- The v4.1 guarantee for deterministic online packing without relocation. -/
theorem packing_v41 :
    (∃ A : OnlineAlg, A.Feasible ∧
      (∀ I x, NoReloc (A.packing I) (A.packing (I ++ [x])) x) ∧
      (∀ I, IsPacking I (A.packing I)) ∧
      (∀ I, (A.cost I : ℝ) ≤ (1569455043497823049 : ℝ) / 1000000000000000000 * OPT I + 8778) ∧
      A.asymptoticRatio ≤ (((1569455043497823049 : ℝ) / 1000000000000000000 : ℝ) : EReal)) ∧
    Constant94a.C94 ≤ (((1569455043497823049 : ℝ) / 1000000000000000000 : ℝ) : EReal) := by
  have h := C94.Temporal.Refinement.global_result
  exact ⟨⟨C94.Cert.c94, C94.Cert.c94_feasible,
           h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

end WUTemporal
