-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceExact

@[expose] public section
namespace C94.Cert
set_option maxRecDepth 200000
set_option Elab.async false
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

/-! ### Section 4B: End-to-End `checkRowG2Core` and `checkG2Chunk` Soundness -/

/-- Validated basic checks and full block scan yield `RowValid tbl t (mkRP r fn fd)`. -/
theorem rowValid_of_checkBasicRow (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    {wLo wHi Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint st.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    RowValid tbl t (mkRP r fn fd) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, hfd_pos, hxy_nat, _, _,
    huv_nat, hv_le, hw_le, hf_le, _, hrk_range, hanc_facts⟩
  obtain ⟨hcv_all, _, _, hk_ex, ha_ex, _⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hrk_le : r.k ≤ 984 := by rcases hrk_range with h | ⟨_, h⟩ <;> omega
  refine ⟨ht_lo, ht_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · show (r.un : ℝ) / r.ud ≤ (r.vn : ℝ) / r.vd
    rw [div_le_div_iff₀ (by exact_mod_cast hud_pos) (by exact_mod_cast hvd_pos)]
    exact_mod_cast huv_nat
  · show (r.vn : ℝ) / r.vd ≤ 1
    rw [div_le_one (by exact_mod_cast hvd_pos)]
    exact_mod_cast hv_le
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · show (r.wn : ℝ) / r.wd ≤ 1
    rw [div_le_one (by exact_mod_cast hwd_pos)]
    exact_mod_cast hw_le
  · show 1 ≤ (fn : ℝ) / fd
    rw [one_le_div (by exact_mod_cast hfd_pos)]
    exact_mod_cast hf_le
  · intro k hthr
    have hk_eq : k = r.k := by
      by_contra hne
      exact not_isThr_of_ne_k hrows hcv_all hk_ex hk904 hrk_le hxpos hypos ht_lo ht_hi hne hthr
    have hk342 : k ≤ 342 := hthr.2.1
    obtain ⟨c, hc, hcj, hct⟩ := hk_ex (by omega)
    have htc := (chkThrClass_facts hrows r (hcv_all c hc) hct ht_lo ht_hi hxpos hypos hud_pos
      hvd_pos hwd_pos hw_le).2.2.2.2 hcj (by omega)
    rw [hcj, ← hk_eq] at htc
    exact htc
  · intro j ha
    unfold mkRP at ha
    split_ifs at ha with hanc_pos
    simp only [Option.some.injEq] at ha
    subst ha
    obtain ⟨h2j, hj342, _, h3y⟩ := hanc_facts hanc_pos
    obtain ⟨c, hc, hcj, hca⟩ := ha_ex hanc_pos
    have haf := chkAncClass_facts hrows r (hcv_all c hc) hca (by omega) hxpos hypos hwd_pos hw_le
    rw [hcj] at haf
    have hy3 : (r.yn : ℝ) / r.yd ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hypos) (by norm_num)]
      have : (3 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h3y
      linarith
    exact ⟨h2j, by change r.anc ≤ 342; omega, hy3, haf.2.2.2.1, haf.2.2.2.2.1,
      by rw [show (mkRP r fn fd).y = (r.yn : ℝ) / r.yd from rfl, haf.2.2.2.2.2.1]; exact haf.2.2.2.2.2.2.1⟩

/-- Surplus pricing package for small/medium items `< 1 - t`. -/
def UnitPricingOK (wt : Item → ℝ) (t R : ℝ) : Prop :=
  ∃ (n : Nat) (D : ℝ) (ps sv : Fin n → ℝ) (prox : Item → Option (Fin n)) (K : ℝ),
    0 ≤ D ∧
    (∀ x : Item, x.size < 1 - t → prox x = none → wt x ≤ D * x.size) ∧
    (∀ (x : Item) (j : Fin n), x.size < 1 - t → prox x = some j →
      ps j < x.size ∧ wt x - D * x.size ≤ sv j) ∧
    (∀ m : Fin n → ℕ, ((∀ j, m j = 0) ∨ (∑ j, (m j : ℝ) * ps j) < 1) →
      ∑ j, (m j : ℝ) * sv j ≤ K) ∧
    D + K ≤ R

/-- Surplus pricing package for gap items `≤ t`. -/
def GapPricingOK (wt : Item → ℝ) (t y R : ℝ) : Prop :=
  ∃ (n : Nat) (D : ℝ) (ps sv : Fin n → ℝ) (prox : Item → Option (Fin n)) (K : ℝ),
    0 ≤ D ∧
    (∀ x : Item, x.size ≤ t → prox x = none → wt x ≤ D * x.size) ∧
    (∀ (x : Item) (j : Fin n), x.size ≤ t → prox x = some j →
      ps j < x.size ∧ wt x - D * x.size ≤ sv j) ∧
    (∀ m : Fin n → ℕ, ((∀ j, m j = 0) ∨ (∑ j, (m j : ℝ) * ps j) < y) →
      ∑ j, (m j : ℝ) * sv j ≤ K) ∧
    1 + y * D + K ≤ R

lemma bin_weight_le_of_unit_gap (wt : Item → ℝ) (t y R : ℝ) (hty : t < y)
    (hbig : ∀ x : Item, 1 - t ≤ x.size → wt x ≤ 1)
    (hU : UnitPricingOK wt t R) (hG : GapPricingOK wt t y R)
    (B : List Item) (hB : load B ≤ 1) : weightOf wt B ≤ R := by
  rcases hU with ⟨n₁, D₁, ps₁, sv₁, prox₁, K₁, hD₁, htiny₁, hdisc₁, hknap₁, hR₁⟩
  rcases hG with ⟨n₂, D₂, ps₂, sv₂, prox₂, K₂, hD₂, htiny₂, hdisc₂, hknap₂, hR₂⟩
  exact bin_weight_le_of_pricing_surp wt t y D₁ D₂ R hty hD₁ hD₂
    Finset.univ ps₁ sv₁ prox₁ K₁ htiny₁
    (fun x j hx hp => let h := hdisc₁ x j hx hp; ⟨Finset.mem_univ _, h.1, h.2⟩)
    (fun m hm => hknap₁ m (hm.imp (fun h j => h j (Finset.mem_univ _)) id))
    hR₁ hbig
    Finset.univ ps₂ sv₂ prox₂ K₂ htiny₂
    (fun x j hx hp => let h := hdisc₂ x j hx hp; ⟨Finset.mem_univ _, h.1, h.2⟩)
    (fun m hm => hknap₂ m (hm.imp (fun h j => h j (Finset.mem_univ _)) id))
    hR₂ B hB

lemma unit_pricing_of_int (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (ents : List (Nat × Nat × Nat)) (budInt : Nat) (sp? : Option (List (Nat × Nat × Nat)))
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1)
    (hok : solveIntList ents 1 1 budInt sp? = true)
    (hcov : ∀ x : Item, x.size < 1 - t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2 : ℝ) / SV)
    (hbud : D + (budInt : ℝ) / SV ≤ R) : UnitPricingOK wt t R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2 : ℝ) / SV
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budInt : ℝ) / SV, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapInt ents (List.ofFn m) < ((1 : Nat) : ℝ) / (1 : Nat) := by
        rw [listCapInt_ofFn]
        simpa [ps] using hsum
      have hval := solveIntList_sound ents 1 1 budInt sp? Nat.one_pos hpos hok (List.ofFn m) hcap
      have hvalR : (listValNat ents (List.ofFn m) : ℝ) ≤ budInt := by exact_mod_cast hval
      have hSV : (0 : ℝ) < SV := by exact_mod_cast SV_pos
      calc ∑ j : Fin ents.length, (m j : ℝ) * sv j
          = (∑ j : Fin ents.length, (m j : ℝ) * (ents[j].2.2 : ℝ)) / SV := by
              simp only [sv, mul_div_assoc']; rw [← Finset.sum_div]
        _ = (listValNat ents (List.ofFn m) : ℝ) / SV := by rw [← listValNat_ofFn ents m]
        _ ≤ (budInt : ℝ) / SV := div_le_div_of_nonneg_right hvalR hSV.le

lemma gap_pricing_of_int (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (yn yd : Nat) (hyd : 0 < yd)
    (ents : List (Nat × Nat × Nat)) (budInt : Nat) (sp? : Option (List (Nat × Nat × Nat)))
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1)
    (hok : solveIntList ents yn yd budInt sp? = true)
    (hcov : ∀ x : Item, x.size ≤ t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2 : ℝ) / SV)
    (hbud : 1 + ((yn : ℝ) / yd) * D + (budInt : ℝ) / SV ≤ R) :
    GapPricingOK wt t ((yn : ℝ) / yd) R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2 : ℝ) / SV
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budInt : ℝ) / SV, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapInt ents (List.ofFn m) < (yn : ℝ) / yd := by
        rw [listCapInt_ofFn]
        simpa [ps] using hsum
      have hval := solveIntList_sound ents yn yd budInt sp? hyd hpos hok (List.ofFn m) hcap
      have hvalR : (listValNat ents (List.ofFn m) : ℝ) ≤ budInt := by exact_mod_cast hval
      have hSV : (0 : ℝ) < SV := by exact_mod_cast SV_pos
      calc ∑ j : Fin ents.length, (m j : ℝ) * sv j
          = (∑ j : Fin ents.length, (m j : ℝ) * (ents[j].2.2 : ℝ)) / SV := by
              simp only [sv, mul_div_assoc']; rw [← Finset.sum_div]
        _ = (listValNat ents (List.ofFn m) : ℝ) / SV := by rw [← listValNat_ofFn ents m]
        _ ≤ (budInt : ℝ) / SV := div_le_div_of_nonneg_right hvalR hSV.le

lemma unit_pricing_of_exact (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (ents : List (Nat × Nat × Nat × Nat)) (budN budD : Nat) (hbudD : 0 < budD)
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2)
    (hok : solveExactList ents 1 1 budN budD = true)
    (hcov : ∀ x : Item, x.size < 1 - t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2)
    (hbud : D + (budN : ℝ) / budD ≤ R) : UnitPricingOK wt t R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2.1 : ℝ) / ents[i].2.2.2
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budN : ℝ) / budD, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapEx ents (List.ofFn m) < ((1 : Nat) : ℝ) / (1 : Nat) := by
        rw [listCapEx_ofFn]
        simpa [ps] using hsum
      have hval := solveExactList_sound ents 1 1 budN budD Nat.one_pos hbudD hpos hok (List.ofFn m) hcap
      simpa [listValEx_ofFn, sv] using hval

lemma gap_pricing_of_exact (wt : Item → ℝ) (t R : ℝ) (D : ℝ) (hD : 0 ≤ D)
    (yn yd : Nat) (hyd : 0 < yd)
    (ents : List (Nat × Nat × Nat × Nat)) (budN budD : Nat) (hbudD : 0 < budD)
    (hpos : ∀ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2)
    (hok : solveExactList ents yn yd budN budD = true)
    (hcov : ∀ x : Item, x.size ≤ t → wt x ≤ D * x.size ∨
      ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt x - D * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2)
    (hbud : 1 + ((yn : ℝ) / yd) * D + (budN : ℝ) / budD ≤ R) :
    GapPricingOK wt t ((yn : ℝ) / yd) R := by
  classical
  let ps : Fin ents.length → ℝ := fun i => (ents[i].1 : ℝ) / ents[i].2.1
  let sv : Fin ents.length → ℝ := fun i => (ents[i].2.2.1 : ℝ) / ents[i].2.2.2
  let prox : Item → Option (Fin ents.length) := fun x =>
    if h : ∃ i : Fin ents.length, ps i < x.size ∧ wt x - D * x.size ≤ sv i then
      some (Classical.choose h)
    else none
  refine ⟨ents.length, D, ps, sv, prox, (budN : ℝ) / budD, hD, ?_, ?_, ?_, hbud⟩
  · intro x hx hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    rcases hcov x hx with hwt | ⟨e, he, _, _, _, hlt, hle⟩
    · exact hwt
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      exact absurd ⟨⟨i, hi⟩, hlt, hle⟩ h
  · intro x j _ hp
    dsimp only [prox] at hp
    split_ifs at hp with h
    simp only [Option.some.injEq] at hp
    subst hp
    exact Classical.choose_spec h
  · intro m hm
    rcases hm with hz | hsum
    · have h0 : ∑ j : Fin ents.length, (m j : ℝ) * sv j = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hz j])
      rw [h0]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcap : listCapEx ents (List.ofFn m) < (yn : ℝ) / yd := by
        rw [listCapEx_ofFn]
        simpa [ps] using hsum
      have hval := solveExactList_sound ents yn yd budN budD hyd hbudD hpos hok (List.ofFn m) hcap
      simpa [listValEx_ofFn, sv] using hval

lemma gap_pricing_of_k904 (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hk904 : ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (D : ℝ) (hD : 0 ≤ D)
    (hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ D)
    (hbud : 1 + ((r.yn : ℝ) / r.yd) * D + 0 ≤ (Rn : ℝ) / Rd) :
    GapPricingOK (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨_, hypos, _, _, _, _, _, _, h2y, _, _, _, _, _, _, _⟩
  obtain ⟨c0, hc0, hc0j, hc0y⟩ := hk904
  obtain ⟨cOrig, hcOrig, hm0⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hinv.1) c0 hc0
  have hc0_cv : initClassValid c0 :=
    sameClsMeta_initClassValid hm0 ((initSweepState_spec hrows).2.2.1 cOrig hcOrig).1
  have hc0_pos := initClassValid_pos hrows hc0_cv
  have hy_le_bM : (r.yn : ℝ) / r.yd ≤ tbl.b tbl.M := by
    change (r.yn : ℝ) / r.yd ≤ tbl.b 983
    rw [← hc0j, ← hc0_pos.2.2.2.2.1, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hc0_pos.2.1)]
    exact_mod_cast hc0y
  have hy_half : (r.yn : ℝ) / r.yd ≤ 1 / 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hypos)]
    have : (2 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h2y
    linarith
  refine ⟨0, D, Fin.elim0, Fin.elim0, fun _ => none, 0, hD, ?_, fun _ j _ hp => by simp at hp,
    fun _ _ => by simp, hbud⟩
  intro x hx _
  have hnot_half : ¬ 1 / 2 < x.size := by linarith
  have hnot_bM : ¬ tbl.b tbl.M < x.size := by linarith
  unfold wt
  rw [ite_eq_right hnot_half, ite_eq_right hnot_bM]
  exact mul_le_mul_of_nonneg_right hD_tiny x.pos.le

/-- One certified row `(r.xn/r.xd, r.yn/r.yd)` establishes both `RowValid` and bin weight `≤ Rn / Rd`. -/
theorem checkRowG2Core_sound (hrows : checkAllRowsOK = true)
    {st' : SweepState} {done todo' : List EvItem} (hinv : SweepInv st' done todo')
    (r : DualRow) {prevYn prevYd fn fd : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo' = true)
    {exU exG : Bool} {spU spG : Option (List (Nat × Nat × Nat))}
    (hcore : checkRowG2Core r st' fn fd exU spU exG spG = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo', t < (e.bpn : ℝ) / e.bpd) :
    RowValid tbl t (mkRP r fn fd) ∧
    ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t (mkRP r fn fd)) B ≤ (Rn : ℝ) / Rd := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo' hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, hwd_pos, hfd_pos, hxy_nat, _, h2y, _, _, hw_le, _, _, hrk_range, _⟩
  have htv := sameClsMeta_initTinyValid hinv.2.1 (initSweepState_spec hrows).2.2.2.1
  have htinyM : 0 < st'.tiny.M := htv.2.2
  set tnRaw := fn * (st'.tiny.P * (r.wd - r.wn) + st'.tiny.Q * r.wn) * Bd
  set tdRaw := fd * st'.tiny.M * r.wd * Bn
  have htd_pos : 0 < tdRaw :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hfd_pos htinyM) hwd_pos) Bn_pos
  set Dint := (SV * tnRaw + tdRaw - 1) / tdRaw
  set wLo := (SV * r.wn) / r.wd
  set wHi := (SV * r.wn + r.wd - 1) / r.wd
  set swLo := SV - wLo
  set swHi := SV - wHi
  obtain ⟨seenK, seenAnc, unitEnts, gapEnts, hscanOpt_eq⟩ :
      ∃ sK sA uE gE, scanBlocksOpt r wLo wHi swLo swHi Dint st'.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) =
        (sK, sA, uE, gE) := by
    cases h : scanBlocksOpt r wLo wHi swLo swHi Dint st'.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0)
    exact ⟨_, _, _, _, rfl⟩
  unfold checkRowG2Core at hcore
  dsimp only at hcore
  have hscan_rw := hscanOpt_eq
  dsimp only [Dint, wLo, wHi, swLo, swHi, tnRaw, tdRaw] at hscan_rw
  rw [hscan_rw] at hcore
  dsimp only at hcore
  simp only [Bool.and_eq_true, Nat.ble_eq] at hcore
  rcases hcore with ⟨⟨⟨hk904_ok, hDint_le_R⟩, hGapInt_le_R⟩, ⟨hseenK, hseenAnc⟩, hsolve⟩
  rw [hseenK, hseenAnc] at hscanOpt_eq
  have hscan_eq : scanBlocksInt r wLo wHi Dint st'.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) =
      (true, true, unitEnts, gapEnts) := by
    dsimp only [wLo, wHi]
    exact scanBlocksOpt_eq_scanBlocksInt hrows hinv.1 hxpos hypos hxy_nat hwd_pos hw_le hrk_range hscanOpt_eq
  have hk904 : r.k = 984 → ∃ c0 ∈ flatCls st'.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd := by
    intro hk
    rw [nat_beq_true hk] at hk904_ok
    cases hb : st'.blocks with
    | nil => rw [hb] at hk904_ok; simp at hk904_ok
    | cons p rest =>
      rcases p with ⟨minJ, cs⟩
      cases cs with
      | nil => rw [hb] at hk904_ok; simp at hk904_ok
      | cons c0 csRest =>
        rw [hb] at hk904_ok
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hk904_ok
        refine ⟨c0, ?_, hk904_ok.1, hk904_ok.2⟩
        rw [flatCls]; simp
  have hrv := rowValid_of_checkBasicRow hrows hinv r hbasic ht_lo ht_hi hk904 hscan_eq
  refine ⟨hrv, ?_⟩
  have hDeff_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (tnRaw : ℝ) / tdRaw := by
    have h0 := tinyD_le_Deff hrows hinv r.wn r.wd fn fd hwd_pos hw_le hfd_pos t hd_lt ht_lt
    dsimp only [tnRaw, tdRaw]
    push_cast at h0 ⊢
    exact h0
  have hDint_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dint : ℝ) / SV :=
    le_trans hDeff_tiny (D_eff_le_Dint tnRaw tdRaw htd_pos)
  have hscan_snd := scanBlocksInt_sound hrows hinv r hbasic ht_lo ht_hi hd_lt ht_lt hDint_tiny hk904 hscan_eq
  rcases hscan_snd with ⟨huPos, hgPos, huCov, hgCov⟩
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  have hRdR : (0 : ℝ) < Rd := by exact_mod_cast Rd_pos
  have hydR : (0 : ℝ) < r.yd := by exact_mod_cast hypos
  have ht_half : t < 1 / 2 := by
    have hy_half : (r.yn : ℝ) / r.yd ≤ 1 / 2 := by
      rw [div_le_iff₀ hydR]
      have : (2 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h2y
      linarith
    linarith
  have hbig : ∀ x : Item, 1 - t ≤ x.size → wt tbl t (mkRP r fn fd) x ≤ 1 := by
    intro x hxt
    have hhalf : 1 / 2 < x.size := by linarith
    rw [Table.WF.wt_huge (τ := tbl) t (mkRP r fn fd) hhalf]
    exact chargeOf_le_one hrv.w0 hrv.w1
  have hty : t < (r.yn : ℝ) / r.yd := ht_hi
  have hDint_nn : 0 ≤ (Dint : ℝ) / SV := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hint_unit_bud : (Dint : ℝ) / SV + (((Rn * SV - Dint * Rd) / Rd : Nat) : ℝ) / SV ≤ (Rn : ℝ) / Rd := by
    have hdiv : ((Rn * SV - Dint * Rd) / Rd) * Rd ≤ Rn * SV - Dint * Rd :=
      Nat.div_mul_le_self _ _
    have hnat : (Dint + (Rn * SV - Dint * Rd) / Rd) * Rd ≤ Rn * SV := by
      calc (Dint + (Rn * SV - Dint * Rd) / Rd) * Rd
          = Dint * Rd + ((Rn * SV - Dint * Rd) / Rd) * Rd := Nat.add_mul _ _ _
        _ ≤ Dint * Rd + (Rn * SV - Dint * Rd) := Nat.add_le_add_left hdiv _
        _ = Rn * SV := Nat.add_sub_of_le hDint_le_R
    have hR : ((Dint : ℝ) + ((Rn * SV - Dint * Rd) / Rd : Nat)) * Rd ≤ Rn * SV := by
      exact_mod_cast hnat
    rw [← add_div, div_le_div_iff₀ hSVR hRdR]
    linarith
  have hint_gap_bud : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) +
      (((Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd) : Nat) : ℝ) / SV ≤ (Rn : ℝ) / Rd := by
    set bg := (Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)
    have hdiv : bg * (Rd * r.yd) ≤ Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd :=
      Nat.div_mul_le_self _ _
    have hnat : (r.yd * SV + r.yn * Dint) * Rd + bg * (Rd * r.yd) ≤ Rn * r.yd * SV := by
      calc (r.yd * SV + r.yn * Dint) * Rd + bg * (Rd * r.yd)
          ≤ (r.yd * SV + r.yn * Dint) * Rd + (Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) :=
            Nat.add_le_add_left hdiv _
        _ = Rn * r.yd * SV := Nat.add_sub_of_le hGapInt_le_R
    have hR : (((r.yd : ℝ) * SV + r.yn * Dint) + bg * r.yd) * Rd ≤ (Rn : ℝ) * (r.yd * SV) := by
      have hcast : (((r.yd * SV + r.yn * Dint) * Rd + bg * (Rd * r.yd) : Nat) : ℝ) ≤ Rn * r.yd * SV := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hden_pos : 0 < (r.yd : ℝ) * SV := mul_pos hydR hSVR
    have hlhs : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) + (bg : ℝ) / SV =
        (((r.yd : ℝ) * SV + r.yn * Dint) + bg * r.yd) / ((r.yd : ℝ) * SV) := by
      field_simp
    rw [hlhs, div_le_div_iff₀ hden_pos hRdR]
    exact hR
  have hint_gap_bud0 : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) + 0 ≤ (Rn : ℝ) / Rd := by
    have hR : ((r.yd : ℝ) * SV + r.yn * Dint) * Rd ≤ (Rn : ℝ) * (r.yd * SV) := by
      have hcast : (((r.yd * SV + r.yn * Dint) * Rd : Nat) : ℝ) ≤ Rn * r.yd * SV := by
        exact_mod_cast hGapInt_le_R
      push_cast at hcast
      linarith
    have hden_pos : 0 < (r.yd : ℝ) * SV := mul_pos hydR hSVR
    have hlhs : 1 + ((r.yn : ℝ) / r.yd) * ((Dint : ℝ) / SV) + 0 =
        ((r.yd : ℝ) * SV + r.yn * Dint) / ((r.yd : ℝ) * SV) := by
      field_simp; ring
    rw [hlhs, div_le_div_iff₀ hden_pos hRdR]
    exact hR
  cases h_ex : exU || exG
  · rw [h_ex] at hsolve
    dsimp only at hsolve
    simp only [Bool.and_eq_true] at hsolve
    rcases hsolve with ⟨huOK, hgOK⟩
    have hU := unit_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
      ((Dint : ℝ) / SV) hDint_nn unitEnts ((Rn * SV - Dint * Rd) / Rd) spU
      huPos huOK huCov hint_unit_bud
    have hG : GapPricingOK (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd) := by
      rcases hrk_range with hrk904 | ⟨_, hrk903⟩
      · exact gap_pricing_of_k904 hrows hinv r hbasic ht_hi (hk904 hrk904)
          ((Dint : ℝ) / SV) hDint_nn hDint_tiny hint_gap_bud0
      · have hk_ne : Nat.beq r.k 984 = false := nat_beq_false (by omega)
        rw [hk_ne] at hgOK; simp only [Bool.false_or] at hgOK
        exact gap_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
          ((Dint : ℝ) / SV) hDint_nn r.yn r.yd hypos gapEnts
          ((Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)) spG
          hgPos hgOK (hgCov hrk903) hint_gap_bud
    exact bin_weight_le_of_unit_gap (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd)
      hty hbig hU hG
  · rw [h_ex] at hsolve
    dsimp only at hsolve
    set Dn := (fracRed tnRaw tdRaw).1
    set Dd := (fracRed tnRaw tdRaw).2
    have hfr := fracRed_eq tnRaw tdRaw htd_pos
    have hDeff_eq : (Dn : ℝ) / Dd = (tnRaw : ℝ) / tdRaw := hfr.2
    have hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dn : ℝ) / Dd := by
      rw [hDeff_eq]; exact hDeff_tiny
    have hDn_nn : 0 ≤ (Dn : ℝ) / Dd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at hsolve
    rcases hsolve with ⟨⟨⟨hDd_pos, hDn_le_R⟩, hGapEx_le_R⟩, huOK, hgOK⟩
    have hDdR : (0 : ℝ) < Dd := by exact_mod_cast hDd_pos
    have hU : UnitPricingOK (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd) := by
      cases hexU : exU
      · rw [hexU] at huOK; dsimp only at huOK
        exact unit_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
          ((Dint : ℝ) / SV) hDint_nn unitEnts ((Rn * SV - Dint * Rd) / Rd) spU
          huPos huOK huCov hint_unit_bud
      · rw [hexU] at huOK; dsimp only at huOK
        set Dlo := (SV * Dn) / Dd
        have huEx := scanUnitExBlocks_sound hrows hinv r hDd_pos rfl rfl rfl rfl rfl
          hbasic ht_lo ht_hi hd_lt ht_lt hD_tiny hk904 hscan_eq
        have hbud : (Dn : ℝ) / Dd + ((Rn * Dd - Dn * Rd : Nat) : ℝ) / (Rd * Dd : Nat) ≤ (Rn : ℝ) / Rd := by
          push_cast [Nat.cast_sub hDn_le_R]
          have : (Dn : ℝ) / Dd + ((Rn : ℝ) * Dd - Dn * Rd) / (Rd * Dd) = (Rn : ℝ) / Rd := by
            field_simp; ring
          exact this.le
        exact unit_pricing_of_exact (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
          ((Dn : ℝ) / Dd) hDn_nn (scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo st'.blocks (0, 1, []))
          (Rn * Dd - Dn * Rd) (Rd * Dd) (Nat.mul_pos Rd_pos hDd_pos) huEx.1 huOK huEx.2 hbud
    have hG : GapPricingOK (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd) := by
      rcases hrk_range with hrk904 | ⟨_, hrk903⟩
      · have hbud0 : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) + 0 ≤ (Rn : ℝ) / Rd := by
          have hR : ((r.yd : ℝ) * Dd + r.yn * Dn) * Rd ≤ (Rn : ℝ) * (r.yd * Dd) := by
            have hcast : (((r.yd * Dd + r.yn * Dn) * Rd : Nat) : ℝ) ≤ Rn * r.yd * Dd := by
              exact_mod_cast hGapEx_le_R
            push_cast at hcast
            linarith
          have hden_pos : 0 < (r.yd : ℝ) * Dd := mul_pos hydR hDdR
          have hlhs : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) + 0 =
              ((r.yd : ℝ) * Dd + r.yn * Dn) / ((r.yd : ℝ) * Dd) := by
            field_simp; ring
          rw [hlhs, div_le_div_iff₀ hden_pos hRdR]
          exact hR
        exact gap_pricing_of_k904 hrows hinv r hbasic ht_hi (hk904 hrk904)
          ((Dn : ℝ) / Dd) hDn_nn hD_tiny hbud0
      · have hk_ne : Nat.beq r.k 984 = false := nat_beq_false (by omega)
        rw [hk_ne] at hgOK; simp only [Bool.false_or] at hgOK
        cases hexG : exG
        · rw [hexG] at hgOK; dsimp only at hgOK
          exact gap_pricing_of_int (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
            ((Dint : ℝ) / SV) hDint_nn r.yn r.yd hypos gapEnts
            ((Rn * r.yd * SV - (r.yd * SV + r.yn * Dint) * Rd) / (Rd * r.yd)) spG
            hgPos hgOK (hgCov hrk903) hint_gap_bud
        · rw [hexG] at hgOK; dsimp only at hgOK
          have hgEx := scanGapExBlocks_sound hrows hinv r hDd_pos hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hD_tiny hscan_eq
          have hbud : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) +
              ((Rn * r.yd * Dd - (r.yd * Dd + r.yn * Dn) * Rd : Nat) : ℝ) / (Rd * r.yd * Dd : Nat) ≤ (Rn : ℝ) / Rd := by
            push_cast [Nat.cast_sub hGapEx_le_R]
            have : 1 + ((r.yn : ℝ) / r.yd) * ((Dn : ℝ) / Dd) +
                ((Rn : ℝ) * r.yd * Dd - (r.yd * Dd + r.yn * Dn) * Rd) / (Rd * r.yd * Dd) = (Rn : ℝ) / Rd := by
              field_simp; ring
            exact this.le
          exact gap_pricing_of_exact (wt tbl t (mkRP r fn fd)) t ((Rn : ℝ) / Rd)
            ((Dn : ℝ) / Dd) hDn_nn r.yn r.yd hypos (scanGapExBlocks r Dn Dd st'.blocks (0, 1, []))
            (Rn * r.yd * Dd - (r.yd * Dd + r.yn * Dn) * Rd) (Rd * r.yd * Dd)
            (Nat.mul_pos (Nat.mul_pos Rd_pos hypos) hDd_pos) hgEx.1 hgOK hgEx.2 hbud
    exact bin_weight_le_of_unit_gap (wt tbl t (mkRP r fn fd)) t ((r.yn : ℝ) / r.yd) ((Rn : ℝ) / Rd)
      hty hbig hU hG

end C94.Cert
