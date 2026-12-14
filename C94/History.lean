module
public import C94.Charging

@[expose] public section


/-!
A lemma on irrevocable matching histories. This file does not claim that
the packing state machine has already been connected to these hypotheses.
All arrival times are natural numbers. X and Y contain creation times in a
single ordinary pool. Matched marks the Y containers eventually paired.
-/
open Finset
namespace C94.History
noncomputable section

def throughTime (A : Finset ℕ) (t : ℕ) : Finset ℕ := A.filter (fun a => a ≤ t)

/-- A positive which could fit a waiting Y cannot be used for a later X.
The four hypotheses cover distinct timestamps, order within the pool,
greedy matching on the arrival of Y, and priority on the arrival of P. -/
structure Priority (X Y Matched : Finset ℕ) (size : ℕ → ℝ)
    (posTime : ℕ → ℕ) (posSize : ℕ → ℝ) (q : ℝ) : Prop where
  strict : ∀ x ∈ X, ∀ y ∈ Y, size x < size y ∧ size y ≤ q
  distinct : ∀ x ∈ X, ∀ y ∈ Y, posTime x ≠ y
  old : ∀ x ∈ X, ∀ y ∈ Y, y ∉ Matched → posTime x < y → y < x →
    1 < posSize x + size y
  new : ∀ x ∈ X, ∀ y ∈ Y, y ∉ Matched → y < x → y < posTime x →
    posSize x + size y ≤ 1 → size y ≤ size x

variable {X Y Matched : Finset ℕ} {size : ℕ → ℝ}
    {posTime : ℕ → ℕ} {posSize : ℕ → ℝ} {q : ℝ}

/-- The first surviving Y is a barrier for the cheap partners of X. -/
theorem order_barrier (h : Priority X Y Matched size posTime posSize q)
    {x y : ℕ} (hx : x ∈ X) (hy : y ∈ Y) (hwait : y ∉ Matched)
    (hbefore : y ≤ x) : 1 - q < posSize x := by
  obtain ⟨hsmall, hlim⟩ := h.strict x hx y hy
  have hl : y < x := lt_of_le_of_ne hbefore (by
    intro eq
    subst y
    exact lt_irrefl _ hsmall)
  by_contra! hc
  have fit : posSize x + size y ≤ 1 := by linarith
  rcases lt_or_gt_of_ne (h.distinct x hx y hy) with hp | hp
  · exact (not_lt.mpr fit) (h.old x hx y hy hwait hp hl)
  · exact (not_le.mpr hsmall) (h.new x hx y hy hwait hl hp fit)

/-- Prefix discrepancy for an arbitrary subfamily of quota types. -/
theorem quota_group (S G : Finset ℕ) (alpha n : ℕ → ℝ)
    (hs : G ⊆ S) (ha : ∑ i ∈ S, alpha i = 1)
    (he : ∀ i ∈ S, n i - alpha i * (∑ k ∈ S, n k) ≤ 1) :
    -(S.card : ℝ) ≤ (∑ i ∈ G, n i) - (∑ i ∈ G, alpha i) * (∑ k ∈ S, n k) ∧
    (∑ i ∈ G, n i) - (∑ i ∈ G, alpha i) * (∑ k ∈ S, n k) ≤ S.card := by
  let e (i : ℕ) := n i - alpha i * (∑ k ∈ S, n k)
  have ht : ∑ i ∈ S, e i = 0 := sum_dev_eq_zero S alpha n ha
  have hup : ∀ A ⊆ S, ∑ i ∈ A, e i ≤ (S.card : ℝ) := by
    intro A hA
    calc
      _ ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum (fun i hi => he i (hA hi))
      _ = (A.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast Finset.card_le_card hA
  have hrest := hup (S \ G) (sdiff_subset)
  have heq := Finset.sum_sdiff hs (f := e)
  rw [ht] at heq
  have heq' : (∑ i ∈ G, n i) - (∑ i ∈ G, alpha i) * (∑ k ∈ S, n k) =
      ∑ i ∈ G, e i := by simp only [e, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [heq']
  exact ⟨by linarith, hup G hs⟩

/-- The minimum of the two rate budgets can be allocated entirely to X. -/
theorem choose_discount (a b e g : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hg : 0 ≤ g) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ e ∧ d*a ≤ g*b ∧ d*a = min (e*a) (g*b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    refine ⟨0, le_rfl, he, ?_, ?_⟩ <;> simp [mul_nonneg hg hb]
  by_cases cmp : e*a ≤ g*b
  · exact ⟨e, he, le_rfl, cmp, (min_eq_left cmp).symm⟩
  have le := le_of_not_ge cmp
  refine ⟨g*b/a, div_nonneg (mul_nonneg hg hb) ha, (div_le_iff₀ h).mpr le, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ h.ne']
  · rw [div_mul_cancel₀ _ h.ne', min_eq_right le]

/-- Count paid discounts. No choice of stream length or order is made here. -/
theorem rebate (h : Priority X Y Matched size posTime posSize q)
    (N : ℕ → ℝ) (a b m d e g : ℝ)
    (hN : ∀ i, 0 ≤ N i) (hm : 0 ≤ m)
    (hx : ∀ i, ((throughTime X i).card : ℝ) ≤ a*N i + m)
    (hy : ∀ i, b*N i - m ≤ ((throughTime Y i).card : ℝ))
    (hd : 0 ≤ d) (hde : d ≤ e) (hg : 0 ≤ g) (hsmall : d+g ≤ 1)
    (hcap : d*a ≤ g*b) :
    d * (X.card : ℝ) ≤
      e * ((X.filter (fun x => 1 - q < posSize x)).card : ℝ) +
      g * (Matched.card : ℝ) + m := by
  let good := X.filter (fun x => 1 - q < posSize x)
  let bad := X.filter (fun x => ¬ 1 - q < posSize x)
  have partition : (good.card : ℝ) + (bad.card : ℝ) = (X.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := X)
      (fun x => 1 - q < posSize x))
  have hbad : d * (bad.card : ℝ) ≤ g * (Matched.card : ℝ) + m := by
    by_cases hn : bad.Nonempty
    · let r := bad.max' hn
      have hlast : r ∈ bad := Finset.max'_mem bad hn
      obtain ⟨hr, low⟩ := Finset.mem_filter.mp hlast
      have hsub : bad ⊆ throughTime X r := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, Finset.le_max' bad i hi⟩
      have hsub' : throughTime Y r ⊆ Matched := by
        intro i hi
        obtain ⟨hi', hle⟩ := Finset.mem_filter.mp hi
        by_contra hno
        exact low (order_barrier h hr hi' hno hle)
      have hx' : (bad.card : ℝ) ≤ a*N r + m :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) (hx r)
      have hy' : b*N r - m ≤ (Matched.card : ℝ) :=
        le_trans (hy r) (by exact_mod_cast Finset.card_le_card hsub')
      have hm' := mul_le_mul_of_nonneg_right hsmall hm
      linarith only [mul_le_mul_of_nonneg_left hx' hd, mul_le_mul_of_nonneg_left hy' hg,
        mul_le_mul_of_nonneg_right hcap (hN r), hm']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp only [card_empty, Nat.cast_zero, mul_zero]
      exact add_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) hm
  change d * (X.card : ℝ) ≤ e * (good.card : ℝ) + g * (Matched.card : ℝ) + m
  rw [← partition, mul_add]
  linarith only [hbad, mul_le_mul_of_nonneg_right hde (Nat.cast_nonneg (α := ℝ) good.card)]

end
#print axioms order_barrier
#print axioms quota_group
#print axioms choose_discount
#print axioms rebate
end C94.History
