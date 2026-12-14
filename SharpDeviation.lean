module
-- WU, v4.1. Refines C94.Charging with a reservation-dependent saving.
-- Contains code derived from Will Kirschenman, Copyright 2026, Apache-2.0.
public import C94.Temporal

@[expose] public section

namespace C94.Temporal.Refinement
open Classical Finset
noncomputable section
set_option maxHeartbeats 2400000

/-- The old proof first threw away r(k) and then replaced k by the largest
    type J. Retain both terms. A saving proportional to 1-ρ in the final
    volume estimate complements the saving proportional to ρ at the minimizer. -/
theorem centered_deficit (S : Finset ℕ) (hS : S.Nonempty) (α r n : ℕ → ℝ) (N : ℝ)
    (hpos : ∀ i ∈ S, 1 ≤ i) (hα : ∀ i ∈ S, 0 ≤ α i) (hsum : ∑ i ∈ S, α i = 1)
    (hr0 : ∀ i ∈ S, 0 ≤ r i) (hr1 : ∀ i ∈ S, r i ≤ 1)
    (he : ∀ i ∈ S, n i - α i * (∑ k ∈ S, n k) ≤ 1)
    (hshape : (60:ℝ)/100 * ((S.card:ℝ)-1) * (S.max' hS:ℕ) ≤
      ((S.max' hS:ℕ):ℝ)-1 + ∑ i ∈ S, (((S.max' hS:ℕ):ℝ) - i))
    (hprice : ∀ i ∈ S, 60/100 ≤ r i ∨ (i:ℝ) ≤ 40/100 * (S.max' hS:ℕ))
    (hN : (∑ i ∈ S, (i : ℝ) * n i) - ((S.max' hS : ℕ) - 1 : ℝ) ≤ N) :
    (∑ i ∈ S, n i * r i) - ((∑ i ∈ S, α i * r i) / ∑ i ∈ S, (i : ℝ) * α i) * N ≤
      (S.card - 1 : ℝ) + (((S.max' hS : ℕ) : ℝ) - 1 + ∑ i ∈ S, (((S.max' hS : ℕ) : ℝ) - i)) /
        ∑ i ∈ S, (i : ℝ) * α i - (60/100)*((S.card:ℝ)-1) := by
  set μ := ∑ i ∈ S, (i : ℝ) * α i with hμ
  set J : ℝ := ((S.max' hS : ℕ) : ℝ) with hJ
  set ρ := ∑ i ∈ S, α i * r i with hρ
  set z := ρ / μ with hz
  set ntot := ∑ k ∈ S, n k with hntot
  have hμ1 : 1 ≤ μ := by
    calc (1 : ℝ) = ∑ i ∈ S, α i := hsum.symm
      _ ≤ μ := Finset.sum_le_sum (fun i hi => by
          have : (1 : ℝ) ≤ i := by exact_mod_cast hpos i hi
          nlinarith [hα i hi])
  have hμpos : 0 < μ := by linarith
  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg (fun i hi => mul_nonneg (hα i hi) (hr0 i hi))
  have hρ1 : ρ ≤ 1 := by
    calc ρ ≤ ∑ i ∈ S, α i := Finset.sum_le_sum (fun i hi => by
          nlinarith [hα i hi, hr0 i hi, hr1 i hi])
      _ = 1 := hsum
  have hz0 : 0 ≤ z := div_nonneg hρ0 hμpos.le
  have hzμ : z * μ = ρ := div_mul_cancel₀ ρ hμpos.ne'
  have hJi : ∀ i ∈ S, (i : ℝ) ≤ J := fun i hi => by
    rw [hJ]; exact_mod_cast S.le_max' i hi
  -- c_i = r_i - i z
  set c : ℕ → ℝ := fun i => r i - i * z with hc
  obtain ⟨k, hk, hkmin⟩ := S.exists_min_image c hS
  have hsumαc : ∑ i ∈ S, α i * c i = 0 := by
    simp only [hc, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i ∈ S, α i * (i * z) = z * μ := by
      rw [hμ, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, hzμ]; ring
  set e : ℕ → ℝ := fun i => n i - α i * ntot with he_def
  have hsume : ∑ i ∈ S, e i = 0 := sum_dev_eq_zero S α n hsum
  -- ∑ n_i c_i = ∑ e_i (c_i - c_k)
  have hnc : ∑ i ∈ S, n i * c i = ∑ i ∈ S, e i * (c i - c k) := by
    have h1 : ∑ i ∈ S, n i * c i = ∑ i ∈ S, e i * c i + ntot * ∑ i ∈ S, α i * c i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; simp only [he_def]; ring
    have h2 : ∑ i ∈ S, e i * (c i - c k) = ∑ i ∈ S, e i * c i - c k * ∑ i ∈ S, e i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, h2, hsumαc, hsume]; ring

  let K := r k + z * (J - k)
  have hterm : ∀ i ∈ S, e i * (c i - c k) ≤ (1 - K) + z * (J - i) := by
    intro i hi
    have h1 := mul_le_mul_of_nonneg_right (show e i ≤ 1 from he i hi)
      (sub_nonneg.mpr (hkmin i hi))
    rw [one_mul] at h1
    refine h1.trans ?_
    dsimp only [K,hc]
    linarith only [hr1 i hi]
  have hsum_erase : ∑ i ∈ S, e i * (c i - c k) ≤ ∑ i ∈ S.erase k, ((1 - K) + z * (J - i)) := by
    rw [← Finset.add_sum_erase S _ hk]
    simp only [sub_self, mul_zero, zero_add]
    exact Finset.sum_le_sum (fun i hi => hterm i (Finset.mem_of_mem_erase hi))
  have herase_eq : ∑ i ∈ S.erase k, ((1-K) + z * (J - i)) =
      ((S.card : ℝ) - 1) * (1-K) + z * ∑ i ∈ S.erase k, (J - i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.card_erase_of_mem hk, Nat.cast_sub (Finset.card_pos.2 hS)]
    ring
  have herase_le : ∑ i ∈ S.erase k, (J - i) ≤ ∑ i ∈ S, (J - i) := by
    rw [← Finset.add_sum_erase S (fun i => J - (i : ℝ)) hk]
    have := hJi k hk; linarith
  -- assemble
  have hQ : ∑ i ∈ S, n i * r i - z * N ≤ ∑ i ∈ S, n i * c i + z * (J - 1) := by
    have hexp : ∑ i ∈ S, n i * c i = ∑ i ∈ S, n i * r i - z * ∑ i ∈ S, (i : ℝ) * n i := by
      simp only [hc, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [hexp]
    nlinarith
  set X := J - 1 + ∑ i ∈ S, (J - i) with hX

  have hμJ : μ ≤ J := by
    calc
      μ ≤ ∑ i ∈ S, J * α i := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_right (hJi i hi) (hα i hi))
      _ = J := by rw [← Finset.mul_sum,hsum,mul_one]
  have hK : (60/100)*ρ ≤ K := by
    dsimp only [K]
    rcases hprice k hk with hr | hr
    · have h0 := mul_nonneg hz0 (sub_nonneg.mpr (hJi k hk))
      linarith only [hr,hρ1,h0]
    · have hkμ : 60/100 * μ ≤ J - k := by
        change (k:ℝ) ≤ 40/100 * J at hr
        linarith only [hr,hμJ]
      have hmul := mul_le_mul_of_nonneg_left hkμ hz0
      linarith only [hmul,hzμ,hr0 k hk]
  have hm : 0 ≤ ((S.card:ℝ)-1) := sub_nonneg.mpr (by exact_mod_cast Finset.card_pos.2 hS)
  let Y := (60/100)*((S.card:ℝ)-1)
  have hY : 0 ≤ Y := mul_nonneg (by norm_num) hm
  have hμX : Y * μ ≤ X := (mul_le_mul_of_nonneg_left hμJ hY).trans hshape
  have hv : z * X + Y * (1-ρ) ≤ X/μ := by
    rw [le_div_iff₀ hμpos]
    calc
      _ = (z * μ) * X + (Y * μ) * (1-ρ) := by ring
      _ ≤ ρ * X + X * (1-ρ) := by
        rw [hzμ]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hμX (sub_nonneg.mpr hρ1))
      _ = X := by ring
  have hsave : Y * ρ ≤ ((S.card:ℝ)-1) * K := by
    calc
      _ = ((S.card:ℝ)-1) * ((60/100)*ρ) := by unfold Y; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hK hm
  have hfinal : ∑ i ∈ S, n i * r i - z * N ≤ ((S.card : ℝ) - 1)*(1-K) + z * X := by
    have hmono := mul_le_mul_of_nonneg_left herase_le hz0
    rw [hX]
    linarith only [hQ,hnc,hsum_erase,herase_eq,hmono]
  change ∑ i ∈ S, n i * r i - z * N ≤ ((S.card : ℝ)-1) + X/μ - Y
  linarith only [hfinal,hv,hsave]

/-- Keep the two separate two-unit losses for ordinary large classes. -/
theorem large_deficit_four {d r₁ r₂ : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) {s : LC} (h : LCInv d s) :
    ((s.n : ℝ) - s.P) * r₁ + s.P * r₂ - ((1 - d) * r₁ + d * r₂) / (1 + d) * s.N ≤ 4 := by
  obtain ⟨hPle, hPge, -, -, hn, -⟩ := h.consequences hd0 hd1
  set ρ := (1 - d) * r₁ + d * r₂
  have hρ0 : 0 ≤ ρ := by
    have : 0 ≤ 1 - d := by linarith
    positivity
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hch : ((s.n : ℝ) - s.P) * r₁ + s.P * r₂ ≤ s.n * ρ + 2 := by
    rcases le_total r₁ r₂ with h12 | h12
    · nlinarith
    · nlinarith
  have hpos : (0 : ℝ) < 1 + d := by linarith
  have hw : (s.n : ℝ) * ρ - 2 ≤ ρ / (1 + d) * s.N := by
    have h1 : ((s.n : ℝ) - 2) * (1 + d) ≤ s.N := by
      have := (le_div_iff₀ hpos).1 (by linarith : (s.n : ℝ) - 2 ≤ s.N / (1 + d)); linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  linarith

end
end C94.Temporal.Refinement
