module
-- WU, V5-C. Recombines the prefix and accounting lemmas of C94.Temporal.
-- Contains code derived from Will Kirschenman, Copyright 2026, Apache-2.0.
public import SharpPools

@[expose] public section

namespace C94.Temporal.Refinement
open Classical Finset C94.Cert
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
attribute [local irreducible] propL bL resL

def savings (τ : Table) : ℝ :=
  4 * ((Icc 2 τ.L).card:ℝ) +
    (60/100) * ((∑ j ∈ Ioc τ.L τ.M, ((τ.stypes j).card:ℝ)) - ((Ioc τ.L τ.M).card:ℝ))

/-- The 3,572 units in the previous bound covered 641 small pools and
    15 tiny bands. After centering, the dynamic surcharge is below the
    saving on the ordinary large and small classes together. -/
theorem absorbs : allowance tbl + 860 ≤ savings tbl := by
  have hl : tbl.L = 342 := rfl
  have hm : tbl.M = 983 := rfl
  have hn : tbl.nb = 15 := rfl
  have hs := extra_eq
  unfold extra at hs
  rw [hl,hm,hn,ttypes_card] at hs
  have hw : (∑ j ∈ Ioc 342 983, ((tbl.stypes j).card:ℝ)) = 3422 := by
    push_cast at hs; linarith only [hs]
  unfold allowance savings Barrier.budget
  rw [hl,hm,hn,ttypes_card,Finset.sum_sub_distrib,← Finset.sum_mul,hw,Finset.sum_const,
    nsmul_eq_mul,Nat.card_Icc,Nat.card_Ioc]
  norm_num

theorem active_cost (τ : Table) (hτ : τ.WF) (hB : 1 / 2 ≤ τ.tinyB) (I : List Item) (t : ℝ)

    (hsep : ∀ B ∈ ((v4 τ hτ).run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res))
    (rp : RowParams) (hv : RowValid τ t rp) (D : Plan t rp) (hd : Balanced τ D)
    (act : Active D) (geo : Geometry τ hτ) :
    ((v4 τ hτ).cost I : ℝ) ≤ weightOf (wt τ D) I + τ.Cconst - savings τ + allowance τ := by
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
  have hbins := list_sum_le (l := s.bins) (fun B hB' => bin_ineq hτ D hF hk hB')
  rw [list_sum_add, list_sum_add, list_sum_add] at hbins
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at hbins
  have e1 := sum_bins_views (earn k t rp) s.bins
  have e2 := sum_bins_views (rhs τ k D) s.bins
  have e3 := sum_bins_views (fun v => (cL k v : ℝ)) s.bins
  rw [← e1, ← e2, ← e3] at hbins
  change (s.bins.length : ℝ) + (s.views.map (earn k t rp)).sum ≤
    (s.views.map (rhs τ k D)).sum + (s.views.map (fun v => (cL k v : ℝ))).sum + (s.bins.map (penalty D)).sum at hbins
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
    if v.1.kind.isL k then 0 else ch D v.1 - contW τ D v.1
  have hrhs : (s.views.map (rhs τ k D)).sum =
      (s.views.map (fun v => contW τ D v.1)).sum + (s.views.map g).sum := by
    rw [← list_sum_add]
    apply list_sum_congr
    intro v _
    simp only [rhs, g]; split_ifs <;> ring
  have hW := weight_views τ hτ D I
  rw [← hs] at hW
  have hg : (s.views.map g).sum ≤ τ.Cconst - 14 - savings τ := by
    rw [pool_decomp hR g]
    -- huge pool
    have hH : (s.views.map (fun v => if v.1.kind.isH then g v else 0)).sum = 0 := by
      refine Eq.trans ?_ (huge_pool hR D)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isH = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        have hk0 : key c.kind = 0 := by cases he : c.kind <;> simp [he,key] at h1 ⊢
        simp [g,h1,h2,ch,hk0]
      · simp [h1]
    -- large classes
    have hL : ∀ j ∈ Icc 2 τ.L,
        (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum ≤ 2 := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        rw [list_sum_congr (g := fun _ => (0 : ℝ))]; · simp
        intro v _; simp only [g]; split_ifs <;> rfl
      · have hnt : ¬ τ.IsThr t j := by
          intro hj'
          rcases hk with hk | -
          · exact hjk (isThr_unique hτ hj' hk)
          · exact hjk (by
              have hex : ∃ j, τ.IsThr t j := ⟨j, hj'⟩
              exact isThr_unique hτ hj' (thrK_spec hex))
        have hcongr : (s.views.map (fun v => if v.1.kind.isL j then g v else 0)).sum =
            (s.views.map (fun v => if v.1.kind.isL j then bill D 0 v.1.res -
              contW τ D v.1 else 0)).sum := by
          apply list_sum_congr
          intro v _
          simp only [g]
          by_cases h1 : v.1.kind.isL j = true
          · have h2 : v.1.kind.isL k = false := by
              by_contra hc; exact hjk (isL_unique h1 (by simpa using hc))
            simp [h1,h2,ch,key_L h1]
          · simp [h1]
        rw [hcongr]
        by_cases ha : rp.anc = some j
        · rw [D.noAnc] at ha; cases ha
        · exact large_saving hτ hR D hnt ha (linked_run τ hτ I j)
    -- small classes
    have hS : ∀ j ∈ Ioc τ.L τ.M,
        (s.views.map (fun v => if v.1.kind.isSmJ j then g v else 0)).sum ≤
          τ.Lsmall j - (60/100)*(((τ.stypes j).card:ℝ)-1) := by
      intro j hj
      obtain ⟨hjL, hjM⟩ := mem_Ioc.1 hj
      refine le_trans (le_of_eq ?_) (small_saving hτ hR D act geo hjL hjM)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isSmJ j = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        have hk0 : key c.kind = j+2 := by cases he : c.kind <;> simp [he,key] at h1 ⊢; simp_all
        simp [g,h1,h2,ch,hk0]
      · simp [h1]
    -- tiny bands
    have hT : ∀ k' ∈ Icc 1 τ.nb,
        (s.views.map (fun v => if v.1.kind.isTiK k' then g v else 0)).sum ≤
          3 * τ.ttypes.card := by
      intro k' hk'
      obtain ⟨hk1, hkn⟩ := mem_Icc.1 hk'
      refine le_trans (le_of_eq ?_) (tiny_pool hτ hB hR D hv.f1 hk1 hkn)
      apply list_sum_congr
      rintro ⟨c, b⟩ _
      by_cases h1 : c.kind.isTiK k' = true
      · have h2 : c.kind.isL k = false := by cases hkd : c.kind <;> simp_all
        have hk0 : key c.kind = 1 := by cases he : c.kind <;> simp [he,key] at h1 ⊢
        simp [g,h1,h2,ch,hk0]
      · simp [h1]
    have hL' := Finset.sum_le_sum hL
    have hS' := Finset.sum_le_sum hS
    have hT' := Finset.sum_le_sum hT
    simp only [Finset.sum_const, nsmul_eq_mul] at hL' hT'
    rw [Nat.card_Icc, show τ.nb + 1 - 1 = τ.nb by omega] at hT'
    rw [hH]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,mul_one] at hS'
    unfold Table.Cconst savings
    linarith only [hL',hS',hT']
  have hpen := penalty_bound τ hτ D act hd I
  rw [← hs] at hpen
  rw [cost_eq τ hτ I, ← hs, hW]
  linarith

theorem concrete (I : List Item) (t : ℝ)
    (hsep : ∀ B ∈ (c94.run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res))
    (rp : RowParams) (hv : RowValid tbl t rp) (D : Plan t rp) (hd : Balanced tbl D)
    (act : Active D) :
    (c94.cost I : ℝ) ≤ weightOf (wt tbl D) I + 7919 := by
  have hh := active_cost tbl tbl_WF tinyB_ge I t hsep rp hv D hd act table_geometry
  unfold c94
  linarith only [hh,absorbs,c94_constant_le_8779]

end
end C94.Temporal.Refinement
