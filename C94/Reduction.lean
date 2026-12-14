module
-- December 2026. Specializes the new accounting result to these 983 quota
-- vectors. Table indexing argument adapted from CertMaster (Apache-2.0).
public import C94.Temporal

@[expose] public section


namespace C94.Temporal
open Classical Finset C94.Cert
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def width (g : ℕ × List (ℕ × ℕ × ℕ × ℕ)) := g.2.length
theorem width_check :
    ((((propL.drop 341).take 641).map (·.2)).map width).sum = 3422 := by decide +kernel

theorem extra_eq : extra tbl = 3572 := by
  have hrows : ((propL.drop 341).take 641).map (·.2) = (List.range' 343 641).map classRow := by
    apply List.ext_getElem
    · simp [hpropKeys.1]
    · intro i h1 h2
      have hi : i < 641 := by simpa using h2
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range']
      rw [classRow_eq_getElem (by omega) (by omega)]
      exact congrArg Prod.snd
        (getElem_idx_eq propL (by rw [hpropKeys.1]; omega) (by rw [hpropKeys.1]; omega) (by omega))
  have hw := width_check
  rw [hrows,List.map_map] at hw
  have hs : (∑ j ∈ Ioc 342 983, ((tbl.stypes j).card : ℝ)) = 3422 := by
    have he : ∀ j ∈ Ioc 342 983, ((tbl.stypes j).card : ℝ) = (width (classRow j) : ℝ) := by
      intro j hj
      obtain ⟨hjL,hjM⟩ := mem_Ioc.mp hj
      obtain ⟨hnd,-⟩ := rowOK_spec (row_facts (j := j) (by omega) (by omega))
      show (((classRow j).2.map (·.1)).toFinset.card : ℝ) = _
      rw [List.toFinset_card_of_nodup hnd,List.length_map]; rfl
    rw [Finset.sum_congr rfl he]
    have he' : (∑ j ∈ Ioc 342 983, (width (classRow j) : ℝ)) =
        (((List.range' 343 641).map (width ∘ classRow)).sum : ℝ) := by
      rw [Nat.Ioc_eq_range',Nat.cast_list_sum,List.map_map]; rfl
    rw [he',hw]; norm_num
  unfold extra
  rw [show tbl.nb = 15 from rfl,show tbl.L = 342 from rfl,show tbl.M = 983 from rfl,
      ttypes_card,hs]
  norm_num

/-- On the fixed machine, any balanced temporal row gives a genuine
online bound for any list with its separating threshold. -/
theorem active_accounting (I : List Item) (t : ℝ)
    (hsep : ∀ B ∈ (c94.run I).bins, B.partner = none →
      (1 / 2 < B.main.res → 1 - B.main.res < t) ∧ (¬ 1 / 2 < B.main.res → t < B.main.res))
    (rp : RowParams) (hv : RowValid tbl t rp) (D : Plan t rp) (hd : Balanced tbl D) :
    (c94.cost I : ℝ) ≤ weightOf (wt tbl D) I + 12351 := by
  have hh := accounting tbl tbl_WF tinyB_ge I t hsep rp hv D hd
  rw [extra_eq] at hh
  unfold c94
  linarith only [hh,c94_constant_le_8779]

/-- An admissible weight function is static or temporal, depending on the row. -/
def Admissible (t : ℝ) (W : Item → ℝ) : Prop :=
  ∃ rp : RowParams, RowValid tbl t rp ∧ (W = C94.wt tbl t rp ∨
    ∃ D : Plan t rp, Balanced tbl D ∧ W = wt tbl D)

theorem online (I : List Item) (E : Finset ℝ) :
    ∃ t, t ∉ E ∧ 0 < t ∧ t < 1 / 2 ∧ ∀ W, Admissible t W →
      (c94.cost I : ℝ) ≤ weightOf W I + 12351 := by
  obtain ⟨t,htE,ht0,ht1,hs⟩ := v4_threshold tbl tbl_WF I E
  refine ⟨t,htE,ht0,ht1,?_⟩
  rintro W ⟨rp,hv,hW | ⟨D,hd,hW⟩⟩
  · subst W
    have hh := v4_accounting tbl tbl_WF tinyB_ge I t ht0 hs rp hv
    unfold c94; linarith only [hh,c94_constant_le_8779]
  · subst W; exact active_accounting I t hs rp hv D hd

/-- Remaining obligation. The rational checker is external. -/
def Pricing (E : Finset ℝ) (R : ℝ) : Prop :=
  ∀ t, t ∉ E → 0 < t → t < 1 / 2 →
    ∃ W, Admissible t W ∧ ∀ B : List Item, load B ≤ 1 → weightOf W B ≤ R

/-- Conditional reduction only. No pricing assumption is installed as a global fact. -/
theorem reduce_to_pricing (E : Finset ℝ) (R : ℝ) (hpr : Pricing E R) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound R 12351 ∧
      c94.asymptoticRatio ≤ (R : EReal) := by
  choose tI htE ht0 ht1 hacc using fun I => online I E
  choose W hW hp using fun I => hpr (tI I) (htE I) (ht0 I) (ht1 I)
  exact weighting_master c94 c94_feasible R 12351 W
    (fun I => hacc I (W I) (hW I)) (fun I B hB => hp I B hB)
end
end C94.Temporal
