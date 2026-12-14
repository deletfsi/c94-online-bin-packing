module
-- WU. Unconditional statements for the three online algorithms.
public import Audit
public import Review
public import WUCheck
public import LowerH

@[expose] public section

namespace WU6
open C94 C94.Cert C94.Temporal.Speed WUChannel WUChannel.Slots
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def Guarantee (B : OnlineAlg) (K : ℝ) : Prop :=
  (∀ I x, NoReloc (B.packing I) (B.packing (I ++ [x])) x) ∧
  (∀ I, IsPacking I (B.packing I)) ∧
  (∀ I, (B.cost I:ℝ) ≤ (1569206000001:ℝ)/1000000000000 * OPT I + K) ∧
  (((1569205600335347181:ℝ)/1000000000000000000:ℝ):EReal) < B.asymptoticRatio ∧
  B.asymptoticRatio ≤ (((1569206000001:ℝ)/1000000000000:ℝ):EReal)

lemma finish_alg (B : OnlineAlg) (K : ℝ) (hf : B.Feasible)
    (hl : (((1569205600335347181:ℝ)/1000000000000000000:ℝ):EReal) < B.asymptoticRatio)
    (hu : B.AdditiveBound ((1569206000001:ℝ)/1000000000000) K) : Guarantee B K := by
  refine ⟨?_,B.isPacking hf,hu,hl,B.asymptoticRatio_le_of_additive hu⟩
  intro I x
  unfold Constant94a.OnlineAlg.packing
  rw [Constant94a.OnlineAlg.run_append_single]
  exact B.noReloc _ _ (B.inv_run I)

theorem global6C : Guarantee c94 7919 :=
  finish_alg c94 7919 c94_feasible C94.Six.strict_lower C94.Temporal.Refinement.additive

theorem global6G : Guarantee G 7964 := by
  apply finish_alg G 7964 (safe c94 c94_feasible) Blocked.strict_lower
  intro I
  linarith only [discount coverage_proved I,Nat.cast_nonneg (α:=ℝ) (WU6.count I)]

theorem global6H : Guarantee alg 7965 := by
  apply finish_alg _ _ feasible Early.strict_lower
  intro I
  have h := savings coverage_proved I
  unfold limit at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (Slots.count I),
    Nat.cast_nonneg (α:=ℝ) (WU6.count (alg.run I).rest)]

theorem proved6 :
    Constant94a.C94 ≤ (((1569206000001:ℝ)/1000000000000:ℝ):EReal) ∧
    Guarantee c94 7919 ∧ Guarantee G 7964 ∧ Guarantee alg 7965 :=
  ⟨C94.Temporal.Refinement.global6C.2.2.2.2,global6C,global6G,global6H⟩

theorem improvements (I : List Item) :
    (alg.cost I:ℝ) + 157206000001/2000000000000 * Slots.count I +
      (16519227:ℝ)/12500000 * WU6.count (alg.run I).rest ≤
      (1569206000001:ℝ)/1000000000000 * OPT I + 7965 :=
  savings coverage_proved I

theorem both_leaders {n : ℕ} {J I : List Item} (h : Mixed n J) (hs : J.Sublist I) :
    (627 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.56 * OPT I + 7967) ∧
    (OPT I ≤ n → (alg.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * OPT I + 7967) ∧
    (1308 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.55 * OPT I + 7967) :=
  mixed_targets coverage_proved h hs

theorem huge_leaders {n : ℕ} {J I : List Item} (h : Slots.Pairs n J) (hs : J.Sublist I) :
    (352 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.56 * OPT I + 7966) ∧
    (734 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.55 * OPT I + 7966) ∧
    (OPT I ≤ n → (alg.cost I:ℝ) ≤ (1543005000001:ℝ)/1000000000000 * OPT I + 7966) :=
  huge_targets coverage_proved h hs

theorem four_orders (n : ℕ) :
    (∀ I, three C94.Six.x1 tail6 n I →
      (alg.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * n + 7967) ∧
    (alg.cost (Blocked.bad n):ℝ) ≤ (1543005000001:ℝ)/1000000000000 * n + 7966 :=
  ⟨fun _ ho => all_three coverage_proved ho,recovered coverage_proved n⟩

theorem obstruction (K : ℝ) :
    (∃ I, (1.56:ℝ)*OPT I + K < (c94.cost I:ℝ)) ∧
    (∃ I, (1.56:ℝ)*OPT I + K < (G.cost I:ℝ)) ∧
    (∃ I, (1.56:ℝ)*OPT I + K < (alg.cost I:ℝ)) :=
  ⟨C94.Six.cannot_156 K,Blocked.cannot_156 K,Early.cannot_156 K⟩
end
end WU6

#print WU6.Guarantee
#print WU6.proved6
#print WU6.improvements
#print WU6.both_leaders
#print WU6.huge_leaders
#print WU6.four_orders
#print WU6.obstruction
#print axioms WU6.proved6
#print axioms WU6.global6C
#print axioms WU6.global6G
#print axioms WU6.global6H
#print axioms WU6.improvements
#print axioms WU6.both_leaders
#print axioms WU6.huge_leaders
#print axioms WU6.four_orders
#print axioms WU6.obstruction
#print axioms WU6.verified
#print axioms WU6.tested
#print axioms WU6.charge_cycle
#print axioms WU6.safe
#print axioms WU6.net
#print axioms WU6.discount
#print axioms WU6.targets
#print axioms WU6.old_three
#print axioms WU6.new_three
#print axioms C94.Six.all_orders
#print axioms C94.Six.strict_lower
#print axioms WU6.Blocked.virtual_bad
#print axioms WU6.Blocked.strict_lower
#print axioms WUChannel.Slots.feasible
#print axioms WUChannel.Slots.mixed_count
#print axioms WUChannel.Slots.nested
#print axioms WUChannel.Slots.Early.run_bad
#print axioms WUChannel.Slots.Early.virtual_bad
#print axioms WUChannel.Slots.Early.strict_lower
