module
-- WU, v4.1. Adapts the small and ordinary-large census in C94.Temporal.
-- Contains code derived from Will Kirschenman, Copyright 2026, Apache-2.0.
public import SharpDeviation
public import SharpPenalty
public import PoolGeometry

@[expose] public section

namespace C94.Temporal.Refinement
open Classical Finset C94.Cert
noncomputable section
set_option maxHeartbeats 2000000
variable {t : ℝ} {rp : RowParams}

structure Active (D : Plan t rp) : Prop where
  high : t ≤ 349/1000
  low : 11/20 ≤ rp.w
  d : ∀ i, D.d i ≤ 7686/50000
  g : ∀ i, D.g i ≤ 11/20

def Geometry (τ : Table) (hτ : τ.WF) : Prop :=
  ∀ j, ∀ hjL : τ.L < j, ∀ hjM : j ≤ τ.M,
    let S := τ.stypes j
    let J : ℝ := (S.max' (hτ.stypes_ne j hjL hjM) : ℕ)
    3/4 ≤ J * τ.ub j ∧
    53/100 * ((S.card:ℝ)-1) * J ≤ J-1 + ∑ i ∈ S, (J - i)

theorem table_geometry : Geometry tbl tbl_WF := fun _ h₁ h₂ => shape h₁ h₂

theorem small_saving {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s)
    (D : Plan t rp) (act : Active D) (geo : Geometry τ hτ) {j : ℕ} (hjL : τ.L < j)
    (hjM : j ≤ τ.M) :
    (s.views.map (fun v => if v.1.kind.isSmJ j then bill D (j+2) v.1.res - contW τ D v.1
      else 0)).sum ≤ τ.Lsmall j - (53/100) * (((τ.stypes j).card:ℝ)-1) := by
  set S := τ.stypes j
  have hS : S.Nonempty := hτ.stypes_ne j hjL hjM
  set n : ℕ → ℝ := fun i => (cenN (cSm j i) s : ℝ) with hn
  set r : ℕ → ℝ := rS τ D j with hr
  set J : ℕ := S.max' hS
  -- container facts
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
  have hch : (s.views.map (fun v => if v.1.kind.isSmJ j then bill D (j+2) v.1.res else 0)).sum =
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
      · simp [r, rS]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]
  -- weight
  set N : ℝ := (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.items.length : ℝ) else 0)).sum
  have hW : (s.views.map (fun v => if v.1.kind.isSmJ j then contW τ D v.1 else 0)).sum =
      zS τ D j * N := by
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, -, -, -, -, -, hy, hj2⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj]
      unfold contW
      rw [weightOf_const (c := zS τ D j) (fun y hy0 =>
        wt_small hτ D hj2 hjL hjM (hy y hy0).1 (hy y hy0).2)]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj]; ring
  -- item count
  have hN : (∑ i ∈ S, (i : ℝ) * n i) - ((J : ℝ) - 1) ≤ N := by
    have htyp : (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.kind.typ : ℝ) else 0)).sum =
        ∑ i ∈ S, n i * i := by
      apply type_sum S (cSm j) _ (fun i => (i : ℝ))
      intro v hv
      by_cases hj : v.1.kind.isSmJ j = true
      · obtain ⟨i₀, hi₀, hk, -⟩ := hfact v hv hj
        rw [ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hk ⊢
        simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and, Kind.typ_small]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hi₀ hn
      · rw [ite_eq_right hj]; simp [hnone v hv (by simpa using hj)]
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isSmJ j then (v.1.kind.typ : ℝ) else 0) -
        ((J : ℝ) - 1) * (cOS j v : ℝ) ≤ (if v.1.kind.isSmJ j then (v.1.items.length : ℝ) else 0) := by
      intro v hv
      by_cases hj : v.1.kind.isSmJ j = true
      · obtain ⟨i₀, hi₀, hk, -, h1, h2, -, -⟩ := hfact v hv hj
        have hJ : i₀ ≤ J := S.le_max' i₀ hi₀
        rw [ite_eq_left hj, ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hk h1 h2 ⊢
        simp only [cOS_mk, hk, Kind.isSmJ_small, beq_self_eq_true, Kind.typ_small, true_and]
        split_ifs with hlt
        · have : (i₀ : ℝ) ≤ J := by exact_mod_cast hJ
          have : (1 : ℝ) ≤ c.items.length := by exact_mod_cast h1
          push_cast; linarith
        · have : (i₀ : ℝ) ≤ c.items.length := by exact_mod_cast not_lt.1 hlt
          push_cast; linarith
      · rw [ite_eq_right hj, ite_eq_right hj]
        rcases v with ⟨c, b⟩
        simp only at hj ⊢
        simp [cOS_mk, hj]
    have hsum := list_sum_le hpt
    rw [list_sum_sub, htyp, list_sum_mul, ← cenN_real] at hsum
    have hO := h.acc.opn.oS j
    have hO' : (cenN (cOS j) s : ℝ) ≤ 1 := by exact_mod_cast hO
    have hJ1 : (1 : ℝ) ≤ J := by
      have := (hτ.stypes_ok j hjL hjM J (S.max'_mem hS)).1; exact_mod_cast this
    have : ∑ i ∈ S, (i : ℝ) * n i = ∑ i ∈ S, n i * i := Finset.sum_congr rfl (fun i _ => by ring)
    nlinarith
  -- quota deviations
  have he : ∀ i ∈ S, n i - τ.salpha j i * (∑ k ∈ S, n k) ≤ 1 := by
    intro i hi
    have := h.quota.qs j hjL hjM i hi
    simp only [n, ← h.acc.ctr.nS]; linarith
  obtain ⟨hres,hshape⟩ := geo j hjL hjM
  have hprice : ∀ i ∈ S, 53/100 ≤ r i ∨ (i:ℝ) ≤ 47/100 * (J:ℝ) := by
    intro i _
    by_cases hv : i * τ.ub j ≤ t
    · right
      have hres' : 3/4 ≤ (J:ℝ) * τ.ub j := hres
      have hpos : 0 < τ.ub j := by
        by_contra! hnon
        have hx := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) J) hnon
        linarith only [hres',hx]
      apply (mul_le_mul_iff_left₀ hpos).mp
      linarith only [hv,act.high,hres']
    · left
      change 53/100 ≤ bill D (j+2) (i * τ.ub j)
      unfold bill
      split
      · rename_i hpos
        linarith only [act.low,D.pmin _ hpos]
      · norm_num
  have hdef := centered_deficit S hS (τ.salpha j) r n N
    (fun i hi => (hτ.stypes_ok j hjL hjM i hi).1) (fun i _ => hτ.salpha_nonneg j i)
    (hτ.salpha_sum j hjL hjM) (fun i _ => bill_nn D)
    (fun i _ => bill_le D) he hshape hprice hN
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hch, hW]
  unfold Table.Lsmall; rw [dite_eq_left hS]
  unfold zS
  exact hdef

theorem large_saving {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s)
    (D : Plan t rp)  {j : ℕ}
    (hnt : ¬ τ.IsThr t j) (hna : rp.anc ≠ some j) :
    (s.views.map (fun v => if v.1.kind.isL j then bill D 0 v.1.res - contW τ D v.1
      else 0)).sum ≤ 4 := by
  set r₁ := r1 τ D j
  set r₂ := r2 τ D j
  set S : ℝ := (cenN (cS j) s : ℝ)
  set P : ℝ := (cenN (cP j) s : ℝ)
  set N : ℝ := (cenN (cN j) s : ℝ)
  have hch : (s.views.map (fun v => if v.1.kind.isL j then bill D 0 v.1.res else 0)).sum ≤
      S * r₁ + P * r₂ := by
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isL j then bill D 0 v.1.res else 0) ≤
        (cS j v : ℝ) * r₁ + (cP j v : ℝ) * r₂ := by
      intro v hv
      by_cases hj : v.1.kind.isL j = true
      · obtain ⟨hj2, hjL, hcls, hcase⟩ := large_fact h hv hj
        have hjM := le_trans hjL hτ.L_le
        have hub := hτ.ub_le_half hj2 hjM
        rw [ite_eq_left hj]
        rcases hcase with ⟨b, hk, x, hx, hr⟩ | ⟨b, hk, ⟨a, ha, hr⟩, h23⟩
        · rcases v with ⟨c, bb⟩
          simp only at hk hx hr ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_single, Kind.isP_single, beq_self_eq_true]
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, one_mul,
            zero_mul, add_zero]
          obtain ⟨hxb, hxu⟩ := hcls x (by rw [hx]; simp)
          rw [hr]
          unfold Table.IsThr at hnt
          have hnt' : ¬ (τ.b j < t ∧ t ≤ τ.ub j) := fun h' => hnt ⟨hj2, hjL, h'⟩
          simp only [r₁, r1]
          rw [plain_neg D (show ¬ 1 / 2 < x.size by linarith),
            plain_neg D (show ¬ 1 / 2 < τ.ub j by linarith)]
          by_cases ht : t ≤ τ.b j
          · rw [ite_eq_right (show ¬ x.size ≤ t by linarith), ite_eq_right (show ¬ τ.ub j ≤ t by linarith)]
          · have : τ.ub j < t := by
              by_contra hc; exact hnt' ⟨not_le.1 ht, not_lt.1 hc⟩
            rw [ite_eq_left (show x.size ≤ t by linarith), ite_eq_left (show τ.ub j ≤ t by linarith)]
        · rcases v with ⟨c, bb⟩
          simp only at hk ha hr h23 ⊢
          simp only [cS_mk, cP_mk, hk, Kind.isS_pair, Kind.isP_pair, beq_self_eq_true]
          simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, one_mul,
            zero_mul, zero_add]
          have := (hcls a ha).2
          exact plain_mono D (by linarith) (by rw [hr]; linarith)
      · rw [ite_eq_right hj]
        rcases v with ⟨c, bb⟩
        simp only at hj
        have h1 : c.kind.isS j = false := by cases hk : c.kind <;> simp_all
        have h2 : c.kind.isP j = false := by cases hk : c.kind <;> simp_all
        simp [h1, h2]
    have := list_sum_le hpt
    rw [list_sum_add] at this
    simp only [S, P, cenN_real]
    have e1 : (s.views.map (fun v => (cS j v : ℝ) * r₁)).sum =
        (s.views.map (fun v => (cS j v : ℝ))).sum * r₁ := by
      rw [mul_comm, ← list_sum_mul]; exact list_sum_congr (fun _ _ => by ring)
    have e2 : (s.views.map (fun v => (cP j v : ℝ) * r₂)).sum =
        (s.views.map (fun v => (cP j v : ℝ))).sum * r₂ := by
      rw [mul_comm, ← list_sum_mul]; exact list_sum_congr (fun _ _ => by ring)
    linarith
  have hW : (s.views.map (fun v => if v.1.kind.isL j then contW τ D v.1 else 0)).sum =
      zL τ D j * N := by
    simp only [N, cenN_real]
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isL j = true
    · obtain ⟨hj2, hjL, hcls, -⟩ := large_fact h hv hj
      rw [ite_eq_left hj]
      rcases v with ⟨c, bb⟩
      simp only at hj hcls ⊢
      simp only [cN_mk, ite_eq_left hj]
      unfold contW
      rw [weightOf_const (c := zL τ D j) (fun y hy0 => by
        rw [wt_large hτ D hj2 hjL (hcls y hy0).1 (hcls y hy0).2, ite_eq_right hnt, ite_eq_right hna])]
      ring
    · rw [ite_eq_right hj]
      rcases v with ⟨c, bb⟩
      simp only at hj
      simp [cN_mk, hj]
  have hlc := h.acc.lc j
  have hdef := large_deficit_four (hτ.d_pos j) (hτ.d_le j) (bill_nn D)
    (bill_le D) (bill_nn D) (bill_le D) hlc
    (r₁ := r₁) (r₂ := r₂)
  have hn : ((lcOf s j).n : ℝ) = S + P := nL_split h j
  have hP : ((lcOf s j).P : ℝ) = P := by
    simp only [lcOf, P]; exact_mod_cast h.acc.ctr.pL j
  have hN : ((lcOf s j).N : ℝ) = N := rfl
  rw [hn, hP, hN] at hdef
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hW]
  unfold zL
  nlinarith



def allowance (τ : Table) : ℝ :=
    (∑ j ∈ Ioc τ.L τ.M, Barrier.budget (τ.stypes j).card) +
      (τ.nb:ℝ) * Barrier.budget τ.ttypes.card

theorem penalty_bound (τ : Table) (hτ : τ.WF) (D : Plan t rp) (act : Active D) (hd : Balanced τ D) (I : List Item) :
    (((v4 τ hτ).run I).bins.map (penalty D)).sum ≤ allowance τ := by
  have h := v4_reach τ hτ I
  rw [list_sum_congr (fun _ hB => penalty_sum D h.inv hB), list_sum_add,
      list_sum_finset,list_sum_finset]
  unfold allowance
  refine add_le_add (Finset.sum_le_sum ?_) ?_
  · intro j hj
    obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hj
    exact Barrier.small_sharp (smRule D j) τ hτ j h1 h2 (fun _ => rfl)
      (act.d (j+2)) (act.g (j+2)) (hd.1 j hj) I
  · have hb := Finset.sum_le_sum (s := Icc 1 τ.nb) (fun k hk =>
        Barrier.tiny_sharp (tiRule D k) τ hτ k (fun _ => rfl) (act.d 1) (act.g 1) (hd.2 k hk) I)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.card_Icc,show τ.nb + 1 - 1 = τ.nb by omega] at hb
    exact hb

end
end C94.Temporal.Refinement
