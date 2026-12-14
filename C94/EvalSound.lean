module
-- A true result for the precise comparison program suffices for all real inputs.
public import C94.EvalCheck

@[expose] public section

namespace C94.Temporal.Eval
open C94.Cert Num Reduced
set_option maxHeartbeats 1200000
attribute [local irreducible] propL bL resL records

@[simp] lemma prepared_size (j : ℕ) : (prepare j).size = bd j := by
  unfold prepare; dsimp only; split <;>rfl
lemma prepared_price (p : Record) (hv : Valid p) (j : ℕ) (h2 : 2 ≤ j) (hh : j ≤ 983) :
    ((prepare j).price p:ℝ) = Menu.low (which p hv) j := by
  by_cases h : j ≤ 342
  · rw [← large_eq p h2 h hv]
    simp only [prepare,h,ite_true,largePrice,threshold,decide_eq_true_eq]
  · rw [← small_eq j (not_le.mp h) hh p hv]
    simp only [prepare,h,ite_false,smallPrice]
    rfl
lemma prepared_high (p : Record) (b : Bound) (j : ℕ) (h2 : 2 ≤ j) (hl : j ≤ 342)
    (hc : (prepare j).high p b = true) :
    (tbl.IsThr (mid p.row) j → fits b (p.row.x,p.row.v)) ∧
    (p.row.anc = some j → fits b (tbl.ancG p.row.y j,tbl.zA p.row.y p.row.w j +
       tbl.ancB p.row.y p.row.w j)) := by
  simp only [prepare,hl,ite_true,Bool.and_eq_true] at hc
  constructor
  · intro ht
    have h := hc.1
    have hw := (thresh_eq p h2 hl).mpr ht
    simp only [threshold,decide_eq_true_eq] at hw
    rw [ite_eq_left hw] at h
    have e := single_sound _ _ _ h
    rw [rat_eq,rat_eq] at e
    exact e
  · intro ht
    have h := hc.2
    rw [ite_eq_left ((anch_eq p h2).mp ht)] at h
    have e := single_sound _ _ _ h
    rw [split_eq,Rat.cast_add,base_eq p h2 hl,beta_eq] at e
    exact e

variable {p : Record} {b : Parcel}
lemma atClass (hc : units.all (testUnit p b) = true) (j : ℕ) (h2 : 2 ≤ j) (hh : j ≤ 983) :
    testUnit p b (prepare j) = true :=
  List.all_eq_true.mp hc _ (List.mem_map.mpr ⟨j,List.mem_range'_1.mpr ⟨h2,by omega⟩,rfl⟩)

lemma both_low (hv : Valid p) (hc : units.all (testUnit p b) = true)
    (j : ℕ) (hj : j ∈ Finset.Icc 2 tbl.M) :
    fits b.whole (tbl.b j,Menu.low (which p hv) j) ∧
      (tbl.b j < mid p.row → fits b.gap (tbl.b j,Menu.low (which p hv) j)) := by
  obtain ⟨h2,hh⟩ := Finset.mem_Icc.mp hj
  have h := atClass hc j h2 hh
  simp only [testUnit,Bool.and_eq_true,prepared_size] at h
  constructor
  · have he := single_sound _ _ _ h.1.1
    rw [bd_eq,prepared_price p hv j h2 hh] at he
    exact he
  · intro ht
    have hw : bd j < middle p := Rat.cast_lt.mp (by rw [bd_eq,middle_eq]; exact ht)
    have u := h.1.2
    rw [ite_eq_left hw] at u
    have he := single_sound _ _ _ u
    rw [bd_eq,prepared_price p hv j h2 hh] at he
    exact he

lemma both_high (hc : units.all (testUnit p b) = true)
    (z : Proxy) (hz : z ∈ Menu.highs (mid p.row) p.row) : fits b.whole z := by
  have he (j : ℕ) (h2 : 2 ≤ j) (hl : j ≤ tbl.L) :=
    prepared_high p b.whole j h2 hl (by
      have h := atClass hc j h2 (le_trans hl tbl_WF.L_le)
      simp only [testUnit,Bool.and_eq_true] at h
      exact h.2)
  rw [Menu.highs,Finset.mem_union] at hz
  rcases hz with hz|hz
  · split at hz
    · rename_i hex
      obtain ⟨j,hj⟩ := hex
      rw [Finset.mem_singleton] at hz
      subst z
      exact (he j hj.1 hj.2.1).1 hj
    · exact (Finset.notMem_empty _ hz).elim
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hj
    obtain ⟨h2,hl⟩ := Finset.mem_Icc.mp hi
    exact (he j h2 hl).2 ha

lemma density_bound (hv : Valid p) (D : ℕ) (hd : rho p * (scale:ℚ) ≤ (D:ℚ)) :
    Menu.density (which p hv) * scale ≤ D := by
  apply le_trans (mul_le_mul_of_nonneg_right (rho_ge p hv) (Nat.cast_nonneg _))
  exact_mod_cast hd

theorem check_sound (hp : p ∈ records.flat) (hc : check p b = true) : CoveredBy p hp b := by
  let hv := Tree.all_valid records_ok p hp
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hy,hw⟩,hg⟩,hh⟩,hu⟩ := hc
  refine ⟨hy,⟨density_bound hv _ hw,?_⟩,⟨density_bound hv _ hg,?_⟩⟩
  · intro z hz
    rw [Menu.whole,Finset.mem_union,Finset.mem_union] at hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      exact (both_low hv hu j hj).1
    · exact both_high hu z hz
    · exact huge_sound p hv _ hh z hz
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hj
    exact (both_low hv hu j hi).2 hs

lemma present {ps : List Record} {bs : List Parcel} (hc : pairs ps bs = true)
    (hp : p ∈ ps) : ∃ b ∈ bs, check p b = true := by
  induction ps generalizing bs with
  | nil => simp at hp
  | cons a ps ih =>
    cases bs with
    | nil => simp [pairs] at hc
    | cons b bs =>
      rw [pairs,Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨b,List.mem_cons_self,hc.1⟩
      · obtain ⟨c,hc',he⟩ := ih hc.2 hp
        exact ⟨c,List.mem_cons_of_mem _ hc',he⟩

theorem coverage {bs : List Parcel} (hc : pairs records.flat bs = true) : Coverage bs := by
  intro p hp
  obtain ⟨b,hb,he⟩ := present hc hp
  exact ⟨b,hb,check_sound hp he⟩

end C94.Temporal.Eval
