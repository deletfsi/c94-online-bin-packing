module
-- WU, v4.1. The two census proofs and the prefix induction adapt C94.Barrier.
-- Contains code derived from Will Kirschenman, Copyright 2026, Apache-2.0.
public import C94.Temporal

@[expose] public section

namespace C94.Barrier
open Classical Finset
noncomputable section
set_option maxHeartbeats 1800000
variable (p : Rule)

/-- Subtract the smallest token before using the one-sided quota error.
    Its own summand is zero, even for an arbitrarily underfull type. -/
lemma centered (S : Finset ℕ) (hS : S.Nonempty) (a n v : ℕ → ℝ)
    (ha : ∑ i ∈ S, a i = 1) (hn : ∀ i ∈ S, 0 ≤ n i)
    (he : ∀ i ∈ S, n i - a i * (∑ k ∈ S, n k) ≤ 1)
    (havg : ∑ i ∈ S, a i * token p (v i) ≤ 0) :
    ∑ i ∈ S, n i * token p (v i) ≤ ((S.card : ℝ) - 1) * (p.d + p.g) := by
  let N := ∑ i ∈ S, n i
  let r := fun i => token p (v i)
  have hN : 0 ≤ N := sum_nonneg hn
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image r hS
  have haux : ∑ i ∈ S, ((n i - a i * N) * (r i - r k)) ≤
      ∑ _i ∈ S.erase k, (p.d + p.g) := by
    rw [← Finset.add_sum_erase S _ hk]
    simp only [sub_self,mul_zero,zero_add]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_of_mem_erase hi
    have h0 := sub_nonneg.mpr (hmin i hi')
    have h1 : r i ≤ p.d := by unfold r token;split_ifs <;> linarith [p.dn,p.gn]
    have h2 : -p.g ≤ r k := by unfold r token;split_ifs <;> linarith [p.dn,p.gn]
    exact (mul_le_mul_of_nonneg_right (he i hi') h0).trans (by rw [one_mul];linarith)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_const,
    nsmul_eq_mul,Finset.card_erase_of_mem hk,Nat.cast_sub (Finset.card_pos.2 hS),
    Nat.cast_one] at haux
  have hz : ∑ i ∈ S, (n i - a i * N) = 0 := sum_dev_eq_zero S a n ha
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul] at hz
  rw [hz,zero_mul,sub_zero] at haux
  have hs : (∑ i ∈ S, (n i - a i * N) * r i) =
      (∑ i ∈ S, n i * r i) - (∑ i ∈ S, a i * r i) * N := by
    rw [Finset.sum_mul,← Finset.sum_sub_distrib];apply Finset.sum_congr rfl
    intro i _;ring
  rw [hs] at haux
  change ∑ i ∈ S, n i * r i ≤ ((S.card : ℝ) - 1) * (p.d + p.g)
  have hneg : (∑ i ∈ S, a i * r i) * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg havg hN
  linarith only [hneg,haux]

def budget (m : ℝ) : ℝ := m * (7686/50000 + 11/20) - 11/20

theorem run_sharp (τ : Table) (hτ : τ.WF) (m : ℝ) (hm : 1 ≤ m)
    (hd : p.d ≤ 7686/50000) (hg : p.g ≤ 11/20)
    (init : ∀ s, Reach τ s → (s.views.map (tokenV p)).sum ≤ (m-1) * (p.d+p.g))
    (I : List Item) : value p ((v4 τ hτ).run I) ≤ budget m := by
  induction I using List.reverseRecOn with
  | nil =>
    change (0 : ℝ) ≤ budget m
    unfold budget; linarith
  | append_singleton I x ih =>
    by_cases hw : waitY p ((v4 τ hτ).run I)
    · exact (waiting p τ hτ I x hw).trans ih
    have hh := (v4 τ hτ).inv_run I
    have h := singleStep p hτ hh (v4_sep τ hτ I) x
    unfold Advance at h
    rw [show cap p ((v4 τ hτ).run I) = p.d from ite_eq_right hw] at h
    rw [OnlineAlg.run_append_single]
    refine h.trans ?_
    have p0 := (when_empty p hh hw).trans (init _ (v4_reach τ hτ I))
    have hb := mul_le_mul_of_nonneg_left (add_le_add hd hg) (sub_nonneg.mpr hm)
    unfold budget
    linarith only [hb,p0,hd]

theorem small_sharp (τ : Table) (hτ : τ.WF) (j : ℕ) (hjL : τ.L < j) (hjM : j ≤ τ.M)
    (hsel : ∀ a, p.sel a = a.isSmJ j)
    (hd : p.d ≤ 7686/50000) (hg : p.g ≤ 11/20)
    (havg : ∑ i ∈ τ.stypes j, τ.salpha j i * token p ((i : ℝ)*τ.ub j) ≤ 0)
    (I : List Item) : value p ((v4 τ hτ).run I) ≤ budget (τ.stypes j).card := by
  apply run_sharp p τ hτ _ _ hd hg _ I
  · exact_mod_cast Finset.card_pos.mpr (hτ.stypes_ne j hjL hjM)
  intro s h
  set S := τ.stypes j
  set n : ℕ → ℝ := fun i => (cenN (cSm j i) s : ℝ)
  set r : ℕ → ℝ := fun i => token p ((i : ℝ)*τ.ub j)
  have hfact : ∀ v ∈ s.views, v.1.kind.isSmJ j = true → ∃ i ∈ S, v.1.kind = Kind.small j i ∧
      v.1.res = i * τ.ub j ∧ 1 ≤ v.1.items.length ∧ v.1.items.length ≤ i ∧
      (∀ y ∈ v.1.items, τ.b j < y.size ∧ y.size ≤ τ.ub j) ∧ 2 ≤ j := by
    intro v hv hj
    have hok := views_contOK h.inv hv
    have hX := (h.acc.vok v hv).1
    unfold ContOK at hok; unfold ContX at hX
    cases hk : v.1.kind <;> rw [hk] at hj hok hX <;> simp at hj
    rename_i j' i; subst hj
    obtain ⟨-, -, hi, hres, hlen, hy⟩ := hok
    obtain ⟨hj2, hy', hne⟩ := hX
    refine ⟨i, hi, rfl, hres, ?_, hlen, fun y hy0 => ⟨hy' y hy0, hy y hy0⟩, hj2⟩
    cases hl : v.1.items with
    | nil => exact absurd hl hne
    | cons a l => simp
  have hnone : ∀ v ∈ s.views, v.1.kind.isSmJ j = false → ∀ i, cSm j i v = 0 := by
    intro v hv hj i
    rcases v with ⟨c, b⟩
    cases hk : c.kind <;> simp_all
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isSmJ j then token p v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    apply type_sum S (cSm j) _ r
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, hi₀, hk, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, hres]
      rcases v with ⟨c, b⟩
      simp only at hk ⊢
      simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and]
      rw [Finset.sum_eq_single i₀]
      · simp [r]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]

  unfold tokenV
  simp only [hsel]
  rw [hch]
  apply centered p S (hτ.stypes_ne j hjL hjM) (τ.salpha j) n (fun i => (i : ℝ)*τ.ub j) (hτ.salpha_sum j hjL hjM) (fun i _ => Nat.cast_nonneg _) _ havg
  intro i hi
  have := h.quota.qs j hjL hjM i hi
  simp only [n, ← h.acc.ctr.nS]; linarith

theorem tiny_sharp (τ : Table) (hτ : τ.WF) (k : ℕ)
    (hsel : ∀ a, p.sel a = a.isTiK k)
    (hd : p.d ≤ 7686/50000) (hg : p.g ≤ 11/20)
    (havg : ∑ i ∈ τ.ttypes, τ.talpha i * token p (τ.T i) ≤ 0)
    (I : List Item) : value p ((v4 τ hτ).run I) ≤ budget τ.ttypes.card := by
  apply run_sharp p τ hτ _ _ hd hg _ I
  · exact_mod_cast Finset.card_pos.mpr hτ.ttypes_ne
  intro s h
  set S := τ.ttypes
  set n : ℕ → ℝ := fun i => (cenN (cTi k i) s : ℝ)
  set r : ℕ → ℝ := fun i => token p (τ.T i)
  have hfact : ∀ v ∈ s.views, v.1.kind.isTiK k = true → ∃ i ∈ S, v.1.kind = Kind.tiny k i ∧
      v.1.res = τ.T i ∧ (∀ y ∈ v.1.items, y.size ≤ τ.bandHi k) := by
    intro v hv hj
    have hok := views_contOK h.inv hv
    unfold ContOK at hok
    cases hkd : v.1.kind <;> rw [hkd] at hj hok <;> simp at hj
    rename_i k' i; subst hj
    obtain ⟨-, -, hi, hres, hy, -⟩ := hok
    exact ⟨i, hi, rfl, hres, fun y hy0 => (hy y hy0).2⟩
  have hnone : ∀ v ∈ s.views, v.1.kind.isTiK k = false → ∀ i, cTi k i v = 0 := by
    intro v hv hj i
    rcases v with ⟨c, b⟩
    cases hkd : c.kind <;> simp_all
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isTiK k then token p v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    apply type_sum S (cTi k) _ r
    intro v hv
    by_cases hj : v.1.kind.isTiK k = true
    · obtain ⟨i₀, hi₀, hk, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, hres]
      rcases v with ⟨c, b⟩
      simp only at hk ⊢
      simp only [cTi_mk, hk, Kind.isTi_tiny, beq_self_eq_true, Bool.true_and]
      rw [Finset.sum_eq_single i₀]
      · simp [r]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]

  unfold tokenV
  simp only [hsel]
  rw [hch]
  apply centered p S hτ.ttypes_ne τ.talpha n τ.T hτ.talpha_sum (fun i _ => Nat.cast_nonneg _) _ havg
  intro i hi
  have := h.quota.qt k i hi
  simp only [n, ← h.acc.ctr.nT]; linarith
end
end C94.Barrier
