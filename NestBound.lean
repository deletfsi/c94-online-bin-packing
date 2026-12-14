module
-- WU. Subsequence bounds for the two simultaneous policies.
public import NestRank

@[expose] public section

namespace WUChannel.Slots
open Classical C94 C94.Cert C94.Temporal.Reduced
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

inductive Pairs : ℕ → List Item → Prop where
  | nil : Pairs 0 []
  | next {h a n L} (hh : H h) (ha : A a) (hl : Pairs n L) : Pairs (n+1) (h::a::L)

def score (i : ℕ) := 3*(i/4) + (i%4 - 1)
lemma inc {h a : Item} (hh : H h) (ha : A a) (k : ℕ) :
    score k + 1 ≤ score (advance (advance k h) a) := by
  have hn : ¬ A h := by intro h';linarith [Asize _ h',hh.1]
  by_cases he : k%4 = 0
  · have hx : (k+1)%4 ≠ 0 := by omega
    rw [show advance k h = k+1 by simp [advance,seek,he,hh],
        show advance (k+1) a = k+1+1 by simp [advance,seek,hx,ha]]
    unfold score;omega
  · rw [show advance k h = k by simp [advance,seek,he,hn],
        show advance k a = k+1 by simp [advance,seek,he,ha]]
    unfold score;omega

theorem pairs_count {n : ℕ} {L : List Item} (hp : Pairs n L) :
    n ≤ 3*count L + 2 := by
  have hv : ∀ i, score i + n ≤ score (L.foldl advance i) := by
    induction hp with
    | nil => exact fun i => le_rfl
    | @next h a n L hh ha _ ih =>
      intro i
      rw [List.foldl_cons,List.foldl_cons]
      have := inc hh ha i
      exact le_trans (by omega) (ih (advance (advance i h) a))
  have := hv 0
  unfold count score at *
  omega


theorem nested (hc : Coverage packets) {n : ℕ} {J I : List Item}
    (h : Mixed n J) (hs : J.Sublist I) :
    (alg.cost I:ℝ) + (5506409:ℝ)/375000000 * n ≤ limit * OPT I + 7965 + 501083219/375000000 := by
  have h1 : (n:ℝ) ≤ 3*count I + 90*WU6.count (alg.run I).rest + 91 := by
    exact_mod_cast mixed_count h hs
  linarith only [savings hc I,h1,Nat.cast_nonneg (α:=ℝ) (count I)]

theorem mixed_targets (hc : Coverage packets) {n : ℕ} {J I : List Item}
    (h : Mixed n J) (hs : J.Sublist I) :
    (627 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.56 * OPT I + 7967) ∧
    (OPT I ≤ n → (alg.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * OPT I + 7967) ∧
    (1308 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.55 * OPT I + 7967) := by
  have h1 := nested hc h hs
  unfold limit at h1
  have h2 := Nat.cast_nonneg (α:=ℝ) (OPT I)
  refine ⟨?_,?_,?_⟩
  · intro h3
    have h4 : (627:ℝ) * OPT I ≤ 1000 * n := by exact_mod_cast h3
    linarith
  · intro h3
    have h4 : (OPT I:ℝ) ≤ n := by exact_mod_cast h3
    linarith
  · intro h3
    have h4 : (1308:ℝ) * OPT I ≤ 1000 * n := by exact_mod_cast h3
    linarith

theorem huge_bound (hc : Coverage packets) {n : ℕ} {J I : List Item}
    (h : Pairs n J) (hs : J.Sublist I) :
    (alg.cost I:ℝ) + (157206000001:ℝ)/6000000000000 * n ≤ limit * OPT I + 7966 := by
  have h1 : n ≤ 3*count I + 2 := by
    have hd : count J ≤ count I :=
      Nat.div_le_div_right (subsequence hs 0 0 le_rfl) (c:=4)
    have := pairs_count h
    omega
  have h2 : (n:ℝ) ≤ 3*count I + 2 := by exact_mod_cast h1
  linarith only [savings hc I,h2,Nat.cast_nonneg (α:=ℝ) (WU6.count (alg.run I).rest)]

theorem huge_targets (hc : Coverage packets) {n : ℕ} {J I : List Item}
    (h : Pairs n J) (hs : J.Sublist I) :
    (352 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.56 * OPT I + 7966) ∧
    (734 * OPT I ≤ 1000 * n → (alg.cost I:ℝ) ≤ 1.55 * OPT I + 7966) ∧
    (OPT I ≤ n → (alg.cost I:ℝ) ≤ (1543005000001:ℝ)/1000000000000 * OPT I + 7966) := by
  have h1 := huge_bound hc h hs
  unfold limit at h1
  have h2 := Nat.cast_nonneg (α:=ℝ) (OPT I)
  refine ⟨?_,?_,?_⟩
  · intro h3
    have h4 : (352:ℝ) * OPT I ≤ 1000 * n := by exact_mod_cast h3
    linarith
  · intro h3
    have h4 : (734:ℝ) * OPT I ≤ 1000 * n := by exact_mod_cast h3
    linarith
  · intro h3
    have h4 : (OPT I:ℝ) ≤ n := by exact_mod_cast h3
    linarith
end
end WUChannel.Slots
