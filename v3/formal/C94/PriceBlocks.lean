-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceInt

@[expose] public section
namespace C94.Cert
set_option maxRecDepth 200000
set_option Elab.async false
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

theorem scanBlocksInt_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd Dint : Nat}
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hDint_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dint : ℝ) / SV)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd) Dint
      st.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) = (true, true, uEnts, gEnts)) :
    (∀ e ∈ uEnts, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ e ∈ gEnts, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ x : Item, x.size < 1 - t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
      ∃ e ∈ uEnts, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV) ∧
    (r.k ≤ 983 → ∀ x : Item, x.size ≤ t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
      ∃ e ∈ gEnts, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, _, h2y, _, _, _, _, _, hrk_range, _⟩
  obtain ⟨hcv_all, hpw, _, hk_ex, _, hprops⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hlast0 : AfterLastS 0 (flatCls st.blocks) :=
    ⟨by norm_num, fun c _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have haux := scanBlocksInt_sound_aux hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_all hprops
    st.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) 0
    (fun _ h => h) hpw
    (fun hrk => by
      have hne904 : Nat.beq r.k 984 = false := nat_beq_false (by omega)
      refine ⟨fun _ => ⟨rfl, rfl, ?_⟩, fun ht => by rw [hne904] at ht; cases ht⟩
      obtain ⟨cK, hcK, hKeq, _⟩ := hk_ex hrk
      exact ⟨cK, hcK, hKeq⟩)
    hlast0 domInt_nil (fun _ h => by simp at h)
  dsimp only at haux
  rw [hscan] at haux
  dsimp only at haux
  have hspec := initSweepState_spec hrows
  have hmapj : (flatCls st.blocks).map (·.j) = (List.range' 2 982).reverse := by
    rw [← flatCls_j_map_eq hinv.1, hspec.1]
  have htiny_wt : ∀ x : Item, ¬ tbl.b tbl.M < x.size →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size := by
    intro x hx
    have hnot_half : ¬ 1 / 2 < x.size := by
      have := tbl_WF.b_le_half tbl_WF.M_ge le_rfl; linarith
    unfold wt
    rw [ite_eq_right hnot_half, ite_eq_right hx]
    exact mul_le_mul_of_nonneg_right hDint_tiny x.pos.le
  refine ⟨haux.2.2.1, haux.2.2.2.1, fun x hx1t => ?_, fun hrk x hxt => ?_⟩
  · by_cases hxM : tbl.b tbl.M < x.size
    · by_cases hxhalf : 1 / 2 < x.size
      · exact haux.2.2.2.2.2.1 x hx1t hxhalf
      · have hcs := tbl_WF.cls_spec hxM (not_lt.1 hxhalf)
        have hjmem : tbl.cls x.size ∈ (flatCls st.blocks).map (·.j) := by
          rw [hmapj, List.mem_reverse, List.mem_range'_1]
          have hcM : tbl.cls x.size ≤ 983 := hcs.2.1
          exact ⟨hcs.1, by omega⟩
        obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
        exact haux.2.2.2.2.1 c hc x hx1t hxM (not_lt.1 hxhalf) hcj.symm
    · exact Or.inl (htiny_wt x hxM)
  · by_cases hxM : tbl.b tbl.M < x.size
    · have hhalf : x.size ≤ 1 / 2 := by
        have hy_half : (r.yn : ℝ) / r.yd ≤ 1 / 2 := by
          rw [div_le_iff₀ (by exact_mod_cast hypos)]
          have : (2 : ℝ) * r.yn ≤ r.yd := by exact_mod_cast h2y
          linarith
        linarith
      have hcs := tbl_WF.cls_spec hxM hhalf
      have hjmem : tbl.cls x.size ∈ (flatCls st.blocks).map (·.j) := by
        rw [hmapj, List.mem_reverse, List.mem_range'_1]
        have hcM : tbl.cls x.size ≤ 983 := hcs.2.1
        exact ⟨hcs.1, by omega⟩
      obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
      exact haux.2.2.2.2.2.2 hrk c hc x hxt hxM hhalf hcj.symm
    · exact Or.inl (htiny_wt x hxM)

lemma wLo_wHi_le_SV (wn wd : Nat) (hwd : 0 < wd) (hw : wn ≤ wd) :
    (SV * wn) / wd ≤ SV ∧ (SV * wn + wd - 1) / wd ≤ SV := by
  have hmul : SV * wn ≤ SV * wd := Nat.mul_le_mul_left SV hw
  refine ⟨Nat.div_le_of_le_mul (by rwa [Nat.mul_comm wd SV]), ?_⟩
  have hlt : SV * wn + wd - 1 < wd * (SV + 1) := by
    have : wd * (SV + 1) = SV * wd + wd := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm wd SV]
    omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

lemma num_eq_pq (wLo wHi swLo swHi P Q : Nat) (hwHi : wHi ≤ SV)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    (match Nat.beq P Q with
     | true => P * SV
     | false => match Nat.ble P Q with | true => P * swHi + Q * wHi | false => P * swLo + Q * wLo) =
    (let wUse := match Nat.ble P Q with | true => wHi | false => wLo
     P * (SV - wUse) + Q * wUse) := by
  cases hbeq : Nat.beq P Q
  · dsimp only
    cases hble : Nat.ble P Q <;> simp [hswLo, hswHi]
  · have heq : P = Q := Nat.eq_of_beq_eq_true hbeq
    subst heq
    have hble : Nat.ble P P = true := Nat.ble_eq.mpr le_rfl
    dsimp only
    rw [hble]; dsimp only
    rw [← Nat.mul_add, Nat.sub_add_cancel hwHi]

lemma scanBlockPlain_eq_above (r : DualRow) (wLo wHi swLo swHi Dint : Nat)
    (hwHi : wHi ≤ SV) (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    ∀ (cs : List ClassSt) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool),
    (∀ c ∈ cs, r.k < c.j ∧ c.bjn * r.yd < r.yn * c.bjd) →
    (cs = [] → bG = bU ∧ aG = aU) →
    scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA =
      let res := scanBlockPlain wLo wHi swLo swHi Dint cs bU aU
      (sK, sA, res.1, res.2, res.1, res.2)
  | [], bU, aU, bG, aG, sK, sA, _, hnil => by
    obtain ⟨rfl, rfl⟩ := hnil rfl
    rfl
  | c :: rest, bU, aU, bG, aG, sK, sA, hprops, _ => by
    have hc := hprops c (by simp)
    have hlt1 : Nat.blt r.k c.j = true := Nat.ble_eq.mpr hc.1
    have hlt2 : Nat.blt (c.bjn * r.yd) (r.yn * c.bjd) = true := Nat.ble_eq.mpr hc.2
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only at hlt1 hlt2
    dsimp only [scanBlockInt]
    rw [hlt1]; dsimp only
    rw [hlt2]; dsimp only
    rw [scanBlockPlain_cons_eq_push wLo wHi swLo swHi Dint hwHi hswLo hswHi]
    dsimp +zetaHave only
    exact scanBlockPlain_eq_above r wLo wHi swLo swHi Dint hwHi hswLo hswHi
      rest _ _ _ _ sK sA (fun c' hc' => hprops c' (by simp [hc'])) (fun _ => ⟨rfl, rfl⟩)

lemma scanBlockPlain_eq_below (r : DualRow) (wLo wHi swLo swHi Dint : Nat)
    (hwHi : wHi ≤ SV) (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    ∀ (cs : List ClassSt) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)),
    (∀ c ∈ cs, c.j < r.k ∧ (0 < r.anc → c.j < r.anc)) →
    scanBlockInt r wLo wHi Dint cs bU aU bG aG true true =
      let res := scanBlockPlain wLo wHi swLo swHi Dint cs bU aU
      (true, true, res.1, res.2, bG, aG)
  | [], bU, aU, bG, aG, _ => rfl
  | c :: rest, bU, aU, bG, aG, hprops => by
    have hc := hprops c (by simp)
    have hlt1 : Nat.blt r.k c.j = false := by
      cases h : Nat.blt r.k c.j
      · rfl
      · have : r.k < c.j := Nat.ble_eq.mp h; omega
    have heq1 : Nat.beq c.j r.k = false := nat_beq_false (by omega)
    have hanc1 : (Nat.blt 0 r.anc && Nat.beq c.j r.anc) = false := by
      cases h1 : Nat.blt 0 r.anc <;> cases h2 : Nat.beq c.j r.anc
      · rfl
      · rfl
      · rfl
      · have ha0 : 0 < r.anc := Nat.ble_eq.mp h1
        have haeq : c.j = r.anc := Nat.eq_of_beq_eq_true h2
        have := hc.2 ha0; omega
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only at hlt1 heq1 hanc1
    dsimp only [scanBlockInt]
    rw [hlt1]; dsimp only
    rw [heq1]; dsimp only
    rw [hanc1]; dsimp only
    rw [scanBlockPlain_cons_eq_push wLo wHi swLo swHi Dint hwHi hswLo hswHi]
    dsimp +zetaHave only
    exact scanBlockPlain_eq_below r wLo wHi swLo swHi Dint hwHi hswLo hswHi
      rest _ _ bG aG (fun c' hc' => hprops c' (by simp [hc']))

lemma scanBlocksOpt_meta (r : DualRow) (wLo wHi swLo swHi Dint : Nat) :
    ∀ blocks bU aU bG aG sK sA,
    let res := scanBlocksOpt r wLo wHi swLo swHi Dint blocks bU aU bG aG sK sA
    (res.1 = true → sK = true ∨ ∃ c ∈ flatCls blocks, c.j = r.k ∧ checkThrClass r c = true) ∧
    (res.2.1 = true → sA = true ∨ ∃ c ∈ flatCls blocks, 0 < r.anc ∧ c.j = r.anc ∧ checkAncClass r c = true)
  | [], bU, aU, bG, aG, sK, sA => by
    simp [scanBlocksOpt, flatCls]
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA => by
    dsimp only [scanBlocksOpt]
    by_cases hlt : r.k < minJ
    · have hblt : Nat.blt r.k minJ = true := Nat.ble_eq.mpr hlt
      rw [hblt]; dsimp only
      have ih := scanBlocksOpt_meta r wLo wHi swLo swHi Dint rest
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).1
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).2
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).1
        (scanBlockPlain wLo wHi swLo swHi Dint cs bU aU).2 sK sA
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · rcases ih.1 h1 with hs | ⟨c, hc, h⟩
        · exact Or.inl hs
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
      · rcases ih.2 h2 with hs | ⟨c, hc, h⟩
        · exact Or.inl hs
        · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
    · have hblt : Nat.blt r.k minJ = false := by
        cases h : Nat.blt r.k minJ
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hlt
      rw [hblt]; dsimp only
      by_cases hseen : sK = true ∧ sA = true
      · have hbs : (sK && sA) = true := by simp [hseen.1, hseen.2]
        rw [hbs]; dsimp only
        refine ⟨fun _ => Or.inl hseen.1, fun _ => Or.inl hseen.2⟩
      · have hbs : (sK && sA) = false := by
          cases sK <;> cases sA <;> simp_all
        rw [hbs]; dsimp only
        have hb := scanBlockInt_seen_mono r wLo wHi Dint cs bU aU bG aG sK sA
        have ih := scanBlocksOpt_meta r wLo wHi swLo swHi Dint rest
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.2.2.2.2
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).1
          (scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA).2.1
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · rcases ih.1 h1 with hsK' | ⟨c, hc, h⟩
          · rcases hb.1 hsK' with hsK | ⟨c, hc, h⟩
            · exact Or.inl hsK
            · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
          · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩
        · rcases ih.2 h2 with hsA' | ⟨c, hc, h⟩
          · rcases hb.2 hsA' with hsA | ⟨c, hc, h⟩
            · exact Or.inl hsA
            · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; left; exact hc, h⟩
          · exact Or.inr ⟨c, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc, h⟩

lemma scanBlocksOpt_eq_scanBlocksInt_aux (r : DualRow) (wLo wHi swLo swHi Dint : Nat)
    (hwHi : wHi ≤ SV) (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) :
    ∀ (blocks : List (Nat × List ClassSt)) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool),
    BlocksSplitInv blocks →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    (∀ c ∈ flatCls blocks, r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) →
    (sK = true → ∀ c ∈ flatCls blocks, c.j < r.k) →
    (sA = true → 0 < r.anc → ∀ c ∈ flatCls blocks, c.j < r.anc) →
    scanBlocksOpt r wLo wHi swLo swHi Dint blocks bU aU bG aG sK sA =
      scanBlocksInt r wLo wHi Dint blocks bU aU bG aG sK sA
  | [], bU, aU, bG, aG, sK, sA, _, _, _, _, _ => rfl
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA, hsplit, hpw, hby, hsK, hsA => by
    have hsplit0 := hsplit [] minJ cs rest rfl
    have hsplit_rest : BlocksSplitInv rest := fun pre m c' post h =>
      hsplit ((minJ, cs) :: pre) m c' post (by simp [h])
    rw [flatCls, List.flatMap_cons] at hpw hby hsK hsA
    dsimp only at hpw hby hsK hsA
    rw [List.map_append] at hpw
    have hpw_rest : ((flatCls rest).map (·.j)).Pairwise (· > ·) :=
      (List.pairwise_append.1 hpw).2.1
    have hby_rest : ∀ c ∈ flatCls rest, r.k < c.j → c.bjn * r.yd < r.yn * c.bjd :=
      fun c hc => hby c (List.mem_append_right _ hc)
    dsimp only [scanBlocksOpt, scanBlocksInt]
    by_cases hlt : r.k < minJ
    · have hblt : Nat.blt r.k minJ = true := Nat.ble_eq.mpr hlt
      rw [hblt]; dsimp only
      have hcs_props : ∀ c ∈ cs, r.k < c.j ∧ c.bjn * r.yd < r.yn * c.bjd := by
        intro c hc
        have hrk_c : r.k < c.j := lt_of_lt_of_le hlt (hsplit0.2.1 c hc)
        exact ⟨hrk_c, hby c (List.mem_append_left _ hc) hrk_c⟩
      have heq_blk := scanBlockPlain_eq_above r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        cs bU aU bG aG sK sA hcs_props (fun hnil => absurd hnil hsplit0.1)
      rw [heq_blk]; dsimp only
      have hsK_rest : sK = true → ∀ c ∈ flatCls rest, c.j < r.k := fun h c hc =>
        hsK h c (List.mem_append_right _ hc)
      have hsA_rest : sA = true → 0 < r.anc → ∀ c ∈ flatCls rest, c.j < r.anc := fun h ha c hc =>
        hsA h ha c (List.mem_append_right _ hc)
      exact scanBlocksOpt_eq_scanBlocksInt_aux r wLo wHi swLo swHi Dint hwHi hswLo hswHi
        rest _ _ _ _ sK sA hsplit_rest hpw_rest hby_rest hsK_rest hsA_rest
    · have hblt : Nat.blt r.k minJ = false := by
        cases h : Nat.blt r.k minJ
        · rfl
        · exact absurd (Nat.ble_eq.mp h) hlt
      rw [hblt]; dsimp only
      by_cases hseen : sK = true ∧ sA = true
      · rcases hseen with ⟨rfl, rfl⟩
        have hbs : (true && true) = true := rfl
        rw [hbs]; dsimp only
        have hcs_props : ∀ c ∈ cs, c.j < r.k ∧ (0 < r.anc → c.j < r.anc) := by
          intro c hc
          exact ⟨hsK rfl c (List.mem_append_left _ hc), fun ha => hsA rfl ha c (List.mem_append_left _ hc)⟩
        have heq_blk := scanBlockPlain_eq_below r wLo wHi swLo swHi Dint hwHi hswLo hswHi
          cs bU aU bG aG hcs_props
        rw [heq_blk]; dsimp only
        have hsK_rest : true = true → ∀ c ∈ flatCls rest, c.j < r.k := fun h c hc =>
          hsK h c (List.mem_append_right _ hc)
        have hsA_rest : true = true → 0 < r.anc → ∀ c ∈ flatCls rest, c.j < r.anc := fun h ha c hc =>
          hsA h ha c (List.mem_append_right _ hc)
        exact scanBlocksOpt_eq_scanBlocksInt_aux r wLo wHi swLo swHi Dint hwHi hswLo hswHi
          rest _ _ bG aG true true hsplit_rest hpw_rest hby_rest hsK_rest hsA_rest
      · have hbs : (sK && sA) = false := by
          cases sK <;> cases sA <;> simp_all
        rw [hbs]; dsimp only
        have hmono := scanBlockInt_seen_mono r wLo wHi Dint cs bU aU bG aG sK sA
        set rb := scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA
        have hsK_rest : rb.1 = true → ∀ c ∈ flatCls rest, c.j < r.k := by
          intro h1 c hc
          rcases hmono.1 h1 with hprev | ⟨c₀, hc₀, hc₀j, _⟩
          · exact hsK hprev c (List.mem_append_right _ hc)
          · have hcross := (List.pairwise_append.1 hpw).2.2 c₀.j (List.mem_map_of_mem hc₀) c.j (List.mem_map_of_mem hc)
            omega
        have hsA_rest : rb.2.1 = true → 0 < r.anc → ∀ c ∈ flatCls rest, c.j < r.anc := by
          intro h2 ha c hc
          rcases hmono.2 h2 with hprev | ⟨c₀, hc₀, _, hc₀a, _⟩
          · exact hsA hprev ha c (List.mem_append_right _ hc)
          · have hcross := (List.pairwise_append.1 hpw).2.2 c₀.j (List.mem_map_of_mem hc₀) c.j (List.mem_map_of_mem hc)
            omega
        exact scanBlocksOpt_eq_scanBlocksInt_aux r wLo wHi swLo swHi Dint hwHi hswLo hswHi
          rest rb.2.2.1 rb.2.2.2.1 rb.2.2.2.2.1 rb.2.2.2.2.2 rb.1 rb.2.1
          hsplit_rest hpw_rest hby_rest hsK_rest hsA_rest

theorem scanBlocksOpt_eq_scanBlocksInt (hrows : checkAllRowsOK = true) {blocks : List (Nat × List ClassSt)}
    (hskel : sameSkeleton initSweepState.blocks blocks)
    {r : DualRow} (hxpos : 0 < r.xd) (hypos : 0 < r.yd) (hxy : r.xn * r.yd < r.yn * r.xd)
    (hwd_pos : 0 < r.wd) (hw_le : r.wn ≤ r.wd) (_hrk_range : r.k = 984 ∨ (2 ≤ r.k ∧ r.k ≤ 983))
    {Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hopt : scanBlocksOpt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd)
      (SV - (SV * r.wn) / r.wd) (SV - (SV * r.wn + r.wd - 1) / r.wd) Dint
      blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) = (true, true, uEnts, gEnts)) :
    scanBlocksInt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd) Dint
      blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) = (true, true, uEnts, gEnts) := by
  have hspec := initSweepState_spec hrows
  have hsplit : BlocksSplitInv blocks := sameSkeleton_blocksSplitInv hskel hspec.2.1
  have hmapj : (flatCls blocks).map (·.j) = (List.range' 2 982).reverse := by
    rw [← flatCls_j_map_eq hskel, hspec.1]
  have hpw : ((flatCls blocks).map (·.j)).Pairwise (· > ·) := by
    rw [hmapj]; exact range_desc_pairwise 2 982
  have hcv_all : ∀ c ∈ flatCls blocks, initClassValid c := fun c hc => by
    obtain ⟨c₀, hc₀, hm⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hskel) c hc
    exact sameClsMeta_initClassValid hm (hspec.2.2.1 c₀ hc₀).1
  have hwHi := (wLo_wHi_le_SV r.wn r.wd hwd_pos hw_le).2
  have hm := scanBlocksOpt_meta r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd)
    (SV - (SV * r.wn) / r.wd) (SV - (SV * r.wn + r.wd - 1) / r.wd) Dint
    blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0)
  have hs1 : (scanBlocksOpt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd)
      (SV - (SV * r.wn) / r.wd) (SV - (SV * r.wn + r.wd - 1) / r.wd) Dint
      blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0)).1 = true := by rw [hopt]
  have hby : ∀ c ∈ flatCls blocks, r.k < c.j → c.bjn * r.yd < r.yn * c.bjd := by
    intro c hc hlt
    have hcv := hcv_all c hc
    have hcp := initClassValid_pos hrows hcv
    have hrk' : r.k ≤ 983 := by have := hcv.2.1; omega
    have hk_ex : ∃ cK ∈ flatCls blocks, cK.j = r.k ∧ checkThrClass r cK = true := by
      rcases hm.1 hs1 with h904 | hfound
      · have := Nat.eq_of_beq_eq_true h904; omega
      · exact hfound
    obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex
    have hKp := initClassValid_pos hrows (hcv_all cK hcK)
    have hKb : (cK.bjn : ℝ) / cK.bjd ≤ (r.xn : ℝ) / r.xd := by
      unfold checkThrClass at hKthr
      simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
      rw [div_le_div_iff₀ (by exact_mod_cast hKp.2.1) (by exact_mod_cast hxpos)]
      exact_mod_cast hKthr.1.1
    have hxyR : (r.xn : ℝ) / r.xd < (r.yn : ℝ) / r.yd := by
      rw [div_lt_div_iff₀ (by exact_mod_cast hxpos) (by exact_mod_cast hypos)]
      exact_mod_cast hxy
    have hlt_b : tbl.b c.j < tbl.b cK.j :=
      tbl_WF.b_strict (by rw [hKeq]; exact hlt) hcv.2.1
    have hcb : (c.bjn : ℝ) / c.bjd < (r.yn : ℝ) / r.yd := by
      calc (c.bjn : ℝ) / c.bjd = tbl.b c.j := hcp.2.2.2.2.1
        _ < tbl.b cK.j := hlt_b
        _ = (cK.bjn : ℝ) / cK.bjd := hKp.2.2.2.2.1.symm
        _ ≤ (r.xn : ℝ) / r.xd := hKb
        _ < (r.yn : ℝ) / r.yd := hxyR
    rw [div_lt_div_iff₀ (by exact_mod_cast hcp.2.1) (by exact_mod_cast hypos)] at hcb
    exact_mod_cast hcb
  have hsK_init : Nat.beq r.k 984 = true → ∀ c ∈ flatCls blocks, c.j < r.k := by
    intro h904 c hc
    have := Nat.eq_of_beq_eq_true h904
    have := (hcv_all c hc).2.1
    omega
  have hsA_init : Nat.beq r.anc 0 = true → 0 < r.anc → ∀ c ∈ flatCls blocks, c.j < r.anc := by
    intro ha0 ha
    have := Nat.eq_of_beq_eq_true ha0
    omega
  rw [← scanBlocksOpt_eq_scanBlocksInt_aux r _ _ _ _ Dint hwHi rfl rfl blocks 0 [] 0 []
    (Nat.beq r.k 984) (Nat.beq r.anc 0) hsplit hpw hby hsK_init hsA_init]
  exact hopt

def ClassCoveredEx (r : DualRow) (t : ℝ) (fn fd Dn Dd : Nat)
    (ents : List (Nat × Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size < 1 - t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2

def GapClassCoveredEx (r : DualRow) (t : ℝ) (fn fd Dn Dd : Nat)
    (ents : List (Nat × Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size ≤ t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2

end C94.Cert
