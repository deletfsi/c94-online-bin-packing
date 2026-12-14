module
-- WU. Adapted from C94.Pools and C94.Accounting.
-- Includes code derived from Will Kirschenman, 2026. Apache-2.0.
public import Coupled

@[expose] public section

namespace C94
open Classical Finset
noncomputable section
set_option maxHeartbeats 3000000
theorem linked_pool {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s) (t : ℝ)
    (rp : RowParams) (hw0 : 0 ≤ rp.w) (hw1 : rp.w ≤ 1) {j : ℕ}
    (hnt : ¬ τ.IsThr t j) (hna : rp.anc ≠ some j) (coupled : Linked (τ.d j) (lcOf s j)) :
    (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res - contW τ t rp v.1
      else 0)).sum ≤ 2 := by
  set r₁ := τ.r1 t rp.w j
  set r₂ := τ.r2 t rp.w j
  set S : ℝ := (cenN (cS j) s : ℝ)
  set P : ℝ := (cenN (cP j) s : ℝ)
  set N : ℝ := (cenN (cN j) s : ℝ)
  have hch : (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res else 0)).sum ≤
      S * r₁ + P * r₂ := by
    have hpt : ∀ v ∈ s.views, (if v.1.kind.isL j then chargeOf t rp.w v.1.res else 0) ≤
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
          simp only [r₁, Table.r1]
          rw [chargeOf_neg (show ¬ 1 / 2 < x.size by linarith),
            chargeOf_neg (show ¬ 1 / 2 < τ.ub j by linarith)]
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
          exact chargeOf_mono_pos hw1 (by linarith) (by rw [hr]; linarith)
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
  have hW : (s.views.map (fun v => if v.1.kind.isL j then contW τ t rp v.1 else 0)).sum =
      τ.zL t rp.w j * N := by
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
      rw [weightOf_const (c := τ.zL t rp.w j) (fun y hy0 => by
        rw [hτ.wt_large t rp hj2 hjL (hcls y hy0).1 (hcls y hy0).2, ite_eq_right hnt, ite_eq_right hna])]
      ring
    · rw [ite_eq_right hj]
      rcases v with ⟨c, bb⟩
      simp only at hj
      simp [cN_mk, hj]
  have hlc := h.acc.lc j
  have hdef := linked_deficit (hτ.d_pos j) (hτ.d_le j) (chargeOf_nonneg hw0 hw1)
    (chargeOf_le_one hw0 hw1) (chargeOf_nonneg hw0 hw1) (chargeOf_le_one hw0 hw1) hlc coupled
    (r₁ := r₁) (r₂ := r₂)
  have hn : ((lcOf s j).n : ℝ) = S + P := nL_split h j
  have hP : ((lcOf s j).P : ℝ) = P := by
    simp only [lcOf, P]; exact_mod_cast h.acc.ctr.pL j
  have hN : ((lcOf s j).N : ℝ) = N := rfl
  rw [hn, hP, hN] at hdef
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _), list_sum_sub, hW]
  unfold Table.zL
  nlinarith

theorem linked_accounting (τ : Table) (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) (I : List Item) (t : ℝ)
    (ht0 : 0 < t)
    (hsep : ∀ B ∈ ((v4 τ hτ).run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res))
    (rp : RowParams) (hv : RowValid τ t rp) :
    ((v4 τ hτ).cost I : ℝ) ≤ weightOf (wt τ t rp) I + τ.Cconst - 4 * ((Icc 2 τ.L).card : ℝ) + 4 := by
  set s : State := (v4 τ hτ).run I with hs
  have hR : Reach τ s := v4_reach τ hτ I
  have hF : FinalOK τ s t rp := ⟨hR, hsep, hv⟩
  set k := thrK τ t
  have hk : τ.IsThr t k ∨ ∀ v ∈ s.views, v.1.kind.isL k = false := by
    by_cases hex : ∃ j, τ.IsThr t j
    · exact Or.inl (thrK_spec hex)
    · right
      intro v hv' 
      have hk0 : k = 0 := thrK_none hex
      by_contra hc
      have := (large_fact hR hv' (by simpa using hc)).1
      omega
  -- sum of the per-bin inequalities
  have hbins := list_sum_le (l := s.bins) (fun B hB' => bin_ineq hτ hF hk hB')
  rw [list_sum_add, list_sum_add] at hbins
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at hbins
  have e1 := sum_bins_views (earn k t rp) s.bins
  have e2 := sum_bins_views (rhs τ k t rp) s.bins
  have e3 := sum_bins_views (fun v => (cL k v : ℝ)) s.bins
  rw [← e1, ← e2, ← e3] at hbins
  change (s.bins.length : ℝ) + (s.views.map (earn k t rp)).sum ≤
    (s.views.map (rhs τ k t rp)).sum + (s.views.map (fun v => (cL k v : ℝ))).sum at hbins
  -- the threshold class
  have hthr : (s.views.map (fun v => (cL k v : ℝ))).sum - 14 ≤ (s.views.map (earn k t rp)).sum := by
    rcases hk with hk | hk
    · have := thr_bound τ hτ I hF hk
      have e : (cenN (cL k) s : ℝ) = (s.views.map (fun v => (cL k v : ℝ))).sum := cenN_real _ _
      rw [← e]; exact this
    · have h1 : (s.views.map (fun v => (cL k v : ℝ))).sum = 0 := by
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        rintro ⟨c, b⟩ hv'; simp [cL_mk, hk _ hv']
      have h2 : (s.views.map (earn k t rp)).sum = 0 := by
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        intro v hv'; exact earn_zero (hk v hv')
      linarith
  -- regroup the right-hand side
  set g : Cont × Bool → ℝ := fun v =>
    if v.1.kind.isL k then 0 else chargeOf t rp.w v.1.res - contW τ t rp v.1
  have hrhs : (s.views.map (rhs τ k t rp)).sum =
      (s.views.map (fun v => contW τ t rp v.1)).sum + (s.views.map g).sum := by
    rw [← list_sum_add]
    apply list_sum_congr
    intro v _
    simp only [rhs, g]; split_ifs <;> ring
  have hW := weight_views τ hτ t rp I
  rw [← hs] at hW
  have hg : (s.views.map g).sum ≤ τ.Cconst - 14 - 4 * ((Icc 2 τ.L).card : ℝ) + 4 := by
    rw [pool_decomp hR g]
    -- huge pool
    have hH : (s.views.map (fun v => if v.1.kind.isH then g v else 0)).sum = 0 := by
      refine Eq.trans ?_ (huge_pool hR t rp)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isH = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        simp [g, h1, h2]
      · simp [h1]
    -- large classes
    have hL : ∀ j ∈ Icc 2 τ.L,
        (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum ≤ 2 + (if rp.anc = some j then 4 else 0) := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp;split <;> norm_num
        intro v _; simp only [g]; split_ifs <;> rfl
      · have hnt : ¬ τ.IsThr t j := by
          intro hj'
          rcases hk with hk | -
          · exact hjk (isThr_unique hτ hj' hk)
          · exact hjk (by
              have hex : ∃ j, τ.IsThr t j := ⟨j, hj'⟩
              exact isThr_unique hτ hj' (thrK_spec hex))
        have hcongr : (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum =
            (s.views.map (fun v => if v.1.kind.isL j then chargeOf t rp.w v.1.res -
              contW τ t rp v.1 else 0)).sum := by
          apply list_sum_congr
          intro v _
          simp only [g]
          by_cases h1 : v.1.kind.isL j = true
          · have h2 : v.1.kind.isL k = false := by
              by_contra hc; exact hjk (isL_unique h1 (by simpa using hc))
            simp [h1, h2]
          · simp [h1]
        rw [hcongr]
        by_cases ha : rp.anc = some j
        · rw [ite_eq_left ha,show (2:ℝ) + 4 = 6 by norm_num]
          exact anchor_pool hτ hR t rp hv ht0 ha
        · rw [ite_eq_right ha,add_zero]
          exact linked_pool hτ hR t rp hv.w0 hv.w1 hnt ha (linked_run τ hτ I j)
    -- small classes
    have hS : ∀ j ∈ Ioc τ.L τ.M,
        (s.views.map (fun v => if v.1.kind.isSmJ j then g v else 0)).sum ≤ τ.Lsmall j := by
      intro j hj
      obtain ⟨hjL, hjM⟩ := mem_Ioc.1 hj
      refine le_trans (le_of_eq ?_) (small_pool hτ hR t rp hv.w0 hv.w1 hjL hjM)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isSmJ j = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        simp [g, h1, h2]
      · simp [h1]
    -- tiny bands
    have hT : ∀ k' ∈ Icc 1 τ.nb,
        (s.views.map (fun v => if v.1.kind.isTiK k' then g v else 0)).sum ≤
          3 * τ.ttypes.card := by
      intro k' hk'
      obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk'
      refine le_trans (le_of_eq ?_) (tiny_pool hτ hB hR t rp hv.w0 hv.w1 hv.f1 hk1 hkn)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isTiK k' = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        simp [g, h1, h2]
      · simp [h1]
    have hAnc : (∑ j ∈ Icc 2 τ.L, if rp.anc = some j then (4:ℝ) else 0) ≤ 4 := by
      cases rp.anc with
      | none => simp
      | some u =>
        simp only [Option.some.injEq,Finset.sum_ite_eq]
        split <;> norm_num
    have hL' := Finset.sum_le_sum hL
    rw [Finset.sum_add_distrib] at hL'
    have hS' := Finset.sum_le_sum hS
    have hT' := Finset.sum_le_sum hT
    simp only [Finset.sum_const, nsmul_eq_mul] at hL' hT'
    rw [Nat.card_Icc, show τ.nb + 1 - 1 = τ.nb by omega] at hT'
    rw [hH]
    unfold Table.Cconst
    linarith
  rw [cost_eq τ hτ I, ← hs, hW]
  linarith


end
end C94
