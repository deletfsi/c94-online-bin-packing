-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceScan

@[expose] public section
namespace C94.Cert
set_option maxRecDepth 200000
set_option Elab.async false
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

def AfterLastS (lastS : ℝ) (rest : List ClassSt) : Prop :=
  lastS ≤ 1 / 2 ∧ ∀ c ∈ rest, lastS ≤ (c.bjn : ℝ) / c.bjd

def ClassCoveredInt (r : DualRow) (t : ℝ) (fn fd Dint : Nat)
    (ents : List (Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size < 1 - t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV

def GapClassCoveredInt (r : DualRow) (t : ℝ) (fn fd Dint : Nat)
    (ents : List (Nat × Nat × Nat)) (j : Nat) : Prop :=
  ∀ x : Item, x.size ≤ t → tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
    wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
    ∃ e ∈ ents, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
      wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV

lemma afterLastS_of_le_ub (hrows : checkAllRowsOK = true) {c : ClassSt} (hcv : initClassValid c)
    {s : ℝ} (hs : s ≤ tbl.ub c.j) (rest : List ClassSt)
    (hrest_cv : ∀ c' ∈ rest, initClassValid c')
    (hrest_lt : ∀ c' ∈ rest, c'.j < c.j) :
    AfterLastS s rest := by
  refine ⟨le_trans hs (tbl_WF.ub_le_half hcv.1 hcv.2.1), fun c' hc' => ?_⟩
  have hcv' := hrest_cv c' hc'
  have hp' := initClassValid_pos hrows hcv'
  have hlt := hrest_lt c' hc'
  have hub_le : tbl.ub c.j ≤ tbl.b c'.j := by
    have hcM : c.j ≤ 983 := hcv.2.1
    unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change c.j - 1 ≤ 983; omega)
  rw [hp'.2.2.2.2.1]
  exact le_trans hs hub_le

lemma pushIntCap_pos (capN capD Dint sn sd pNum pDen bestV : Nat) (acc : List (Nat × Nat × Nat))
    (hsn : 0 < sn) (hsd : 0 < sd) (hacc : ∀ e ∈ acc, 0 < e.1 ∧ 0 < e.2.1) :
    ∀ e ∈ (pushIntCap capN capD Dint sn sd pNum pDen bestV acc).2, 0 < e.1 ∧ 0 < e.2.1 := by
  intro e he
  unfold pushIntCap at he
  cases h : Nat.blt (sn * capD) (capN * sd) <;> simp only [h] at he
  · exact hacc e he
  · unfold pushInt1 at he
    cases h2 : Nat.ble (pNum * sd) (pDen * (bestV * sd + Dint * sn)) <;> simp only [h2] at he
    · rcases List.mem_cons.1 he with rfl | he'
      · exact ⟨hsn, hsd⟩
      · exact hacc e he'
    · exact hacc e he

lemma scanBlockInt_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dint : Nat)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 983 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c) :
    ∀ (cs tailCls : List ClassSt) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool) (lastS : ℝ),
    (∀ c ∈ cs, c ∈ flatCls st.blocks) →
    (∀ c ∈ tailCls, c ∈ flatCls st.blocks) →
    ((cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·)) →
    (∀ c ∈ cs,
      (r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) ∧
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) →
    (r.k ≤ 983 →
      (sK = false → bG = bU ∧ aG = aU ∧ ∃ cK ∈ cs ++ tailCls, cK.j = r.k) ∧
      (sK = true → (∀ c ∈ cs ++ tailCls, c.j < r.k) ∧
        ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true)) →
    AfterLastS lastS (cs ++ tailCls) →
    DomInt lastS bU aU →
    (∀ e ∈ aG, 0 < e.1 ∧ 0 < e.2.1) →
    let wLo := (SV * r.wn) / r.wd
    let wHi := (SV * r.wn + r.wd - 1) / r.wd
    let res := scanBlockInt r wLo wHi Dint cs bU aU bG aG sK sA
    (∀ e ∈ aU, e ∈ res.2.2.2.1) ∧
    (r.k ≤ 983 → ∀ e ∈ aG, e ∈ res.2.2.2.2.2) ∧
    (∀ e ∈ res.2.2.2.2.2, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∃ lastS', AfterLastS lastS' tailCls ∧ DomInt lastS' res.2.2.1 res.2.2.2.1) ∧
    (∀ c ∈ cs, ClassCoveredInt r t fn fd Dint res.2.2.2.1 c.j) ∧
    (r.k ≤ 983 →
      (res.1 = false → res.2.2.2.2.1 = res.2.2.1 ∧ res.2.2.2.2.2 = res.2.2.2.1 ∧
        ∃ cK ∈ tailCls, cK.j = r.k) ∧
      (res.1 = true → (∀ c ∈ tailCls, c.j < r.k) ∧
        ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true) ∧
      (∀ c ∈ cs, GapClassCoveredInt r t fn fd Dint res.2.2.2.2.2 c.j))
  | [], tailCls, bU, aU, bG, aG, sK, sA, lastS, _, _, _, _, hsK_rel, hlast, hdomU, haG_pos => by
    simp only [scanBlockInt, List.nil_append] at hlast hsK_rel ⊢
    refine ⟨fun _ h => h, fun _ _ h => h, haG_pos, ⟨lastS, hlast, hdomU⟩, (fun _ hc => by cases hc), fun hrk => ?_⟩
    exact ⟨(hsK_rel hrk).1, (hsK_rel hrk).2, fun _ hc => by cases hc⟩
  | c :: cs, tailCls, bU, aU, bG, aG, sK, sA, lastS, hmem_cs, hmem_tail, hpw, hprops, hsK_rel, hlast, hdomU, haG_pos => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, hfd_pos, hxy_nat, _, h2y, huv_nat, hv_le, hw_le, _, _, hrk_range, hanc_facts⟩
    have hc_mem : c ∈ flatCls st.blocks := hmem_cs c (by simp)
    have hcv := hcv_blk c hc_mem
    have hcp := initClassValid_pos hrows hcv
    have hprops_c := hprops c (by simp)
    have hpw_cons : ∀ c' ∈ cs ++ tailCls, c'.j < c.j := by
      have hp1 := hpw
      simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1
      intro c' hc'
      rcases List.mem_append.1 hc' with hm | hm
      · exact hp1.1 c'.j (List.mem_append_left _ (List.mem_map_of_mem hm))
      · exact hp1.1 c'.j (List.mem_append_right _ (List.mem_map_of_mem hm))
    have hpw_tail : (cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·) := by
      have hp1 := hpw; simp only [List.cons_append, List.map_cons, List.pairwise_cons] at hp1; exact hp1.2
    have hlast_c : lastS ≤ (c.bjn : ℝ) / c.bjd := hlast.2 c (by simp)
    have hb_le_ub : (c.bjn : ℝ) / c.bjd ≤ tbl.ub c.j := by
      rw [hcp.2.2.2.2.1]; exact le_of_lt (tbl_WF.ub_gt_b (by have := hcv.1; omega) hcv.2.1)
    have hc_other_bound : ∀ wUse, wUse = (if Nat.ble c.P c.Q then (SV * r.wn + r.wd - 1) / r.wd else (SV * r.wn) / r.wd) →
        ((c.P : ℝ) * (1 - (r.wn : ℝ) / r.wd) + (c.Q : ℝ) * ((r.wn : ℝ) / r.wd)) / c.M ≤
          ((c.P * (SV - wUse) + c.Q * wUse : Nat) : ℝ) / ((c.M : ℝ) * SV) := by
      intro wUse hwU
      have hwu := w_int_upper_sound c.P c.Q r.wn r.wd hwd_pos hw_le
      dsimp only at hwu
      rw [← hwU] at hwu
      have hMR : (0 : ℝ) < c.M := by exact_mod_cast hcv.2.2.2.2.2.1
      simpa [div_div, mul_comm] using div_le_div_of_nonneg_right hwu.2.2 hMR.le
    rcases c with ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩
    dsimp only at hcv hcp hprops_c hpw_cons hlast_c hb_le_ub hc_other_bound
    have hj903 : j ≤ 983 := hcv.2.1
    have hrk_le904 : r.k ≤ 984 := by rcases hrk_range with h904 | ⟨_, hle⟩ <;> omega
    set wLo := (SV * r.wn) / r.wd
    set wHi := (SV * r.wn + r.wd - 1) / r.wd
    set wUse := match Nat.ble P Q with | true => wHi | false => wLo
    set num := P * (SV - wUse) + Q * wUse
    have hM_pos : 0 < M := hcv.2.2.2.2.2.1
    have hwu_eq : wUse = (if Nat.ble P Q then wHi else wLo) := by
      dsimp only [wUse]; cases Nat.ble P Q <;> rfl
    dsimp only [scanBlockInt]
    by_cases hrkj : r.k < j
    · have hblt : Nat.blt r.k j = true := Nat.ble_eq.mpr hrkj
      have hby_lt : bjn * r.yd < r.yn * bjd := hprops_c.1 hrkj
      have hby_bl : Nat.blt (bjn * r.yd) (r.yn * bjd) = true := Nat.ble_eq.mpr hby_lt
      rw [hblt, hby_bl]; dsimp only
      have hrk903 : r.k ≤ 983 := by omega
      have hsK_false : sK = false := by
        by_contra hsKt
        have hst : sK = true := by cases sK <;> simp_all
        have hltj : j < r.k := ((hsK_rel hrk903).2 hst).1 ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ (by simp)
        omega
      obtain ⟨hbGU, haGU, cK_mem⟩ := (hsK_rel hrk903).1 hsK_false
      have hcK_tail : ∃ cK ∈ cs ++ tailCls, cK.j = r.k := by
        obtain ⟨cK, hcK, hKeq⟩ := cK_mem
        rcases List.mem_cons.1 hcK with rfl | hcK'
        · exfalso; dsimp only at hKeq; omega
        · exact ⟨cK, hcK', hKeq⟩
      obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd num M bU aU hcp.1 hcp.2.1 hM_pos hlast_c hdomU
      set p1 := pushInt1 Dint bjn bjd num M bU aU
      have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
        (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
        hpw_cons
      have haG1_pos : ∀ e ∈ p1.2, 0 < e.1 ∧ 0 < e.2.1 := fun e he => let h := hdom1.1 e he; ⟨h.1, h.2.1⟩
      have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
        cs tailCls p1.1 p1.2 p1.1 p1.2 sK sA ((bjn : ℝ) / bjd)
        (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
        (fun c' hc' => hprops c' (by simp [hc']))
        (fun _ => ⟨fun _ => ⟨rfl, rfl, hcK_tail⟩, fun hst => absurd hst (by simp [hsK_false])⟩) hlast1 hdom1 haG1_pos
      refine ⟨fun e he => ih.1 e (pushInt1_sub Dint bjn bjd num M bU aU e he),
              fun _ e he => ih.2.1 hrk903 e (by rw [haGU] at he; exact pushInt1_sub Dint bjn bjd num M bU aU e he),
              ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
      · rcases List.mem_cons.1 hc' with rfl | hc''
        · intro x _ hbx hx_half hcls
          have hcls' := tbl_WF.cls_spec hbx hx_half
          rw [hcls] at hcls'
          have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi (by omega : j ≠ r.k)
          have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcls'.2.2.1 hcls'.2.2.2
          have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
            rw [hwt]; exact hc_other_bound wUse hwu_eq
          have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcls'.2.2.1
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
        · exact ih.2.2.2.2.1 c' hc''
      · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with rfl | hc''
        · intro x _ hbx hx_half hcls
          have hcls' := tbl_WF.cls_spec hbx hx_half
          rw [hcls] at hcls'
          have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi (by omega : j ≠ r.k)
          have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcls'.2.2.1 hcls'.2.2.2
          have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
            rw [hwt]; exact hc_other_bound wUse hwu_eq
          have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcls'.2.2.1
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
        · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
    · have hblt : Nat.blt r.k j = false := by
        cases hb : Nat.blt r.k j
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hrkj
      rw [hblt]; dsimp only
      by_cases hjrk : j = r.k
      · have heq : Nat.beq j r.k = true := nat_beq_true hjrk
        have hct : checkThrClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ = true := hprops_c.2.1 hjrk
        rw [heq, hct]; dsimp only
        have hrk903 : r.k ≤ 983 := by omega
        have hsK_false : sK = false := by
          by_contra hsKt
          have hst : sK = true := by cases sK <;> simp_all
          have hltj : j < r.k := ((hsK_rel hrk903).2 hst).1 ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ (by simp)
          omega
        obtain ⟨hbGU, haGU, _⟩ := (hsK_rel hrk903).1 hsK_false
        rw [hbGU, haGU]
        have htc := chkThrClass_facts hrows r hcv hct ht_lo ht_hi hxpos hypos hud_pos hvd_pos hwd_pos hw_le
        set pGap := if h342 : r.k ≤ 342 then pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU
                    else pushIntCap r.yn r.yd Dint bjn bjd num M bU aU
        have hgap_sub : ∀ e ∈ aU, e ∈ pGap.2 := by
          intro e he; dsimp only [pGap]; split_ifs <;> exact pushIntCap_sub _ _ _ _ _ _ _ _ _ e he
        by_cases h342 : r.k ≤ 342
        · have hbl342 : Nat.ble r.k 342 = true := Nat.ble_eq.mpr h342
          rw [hbl342]; dsimp only
          have hK_thr : tbl.IsThr t j := ⟨hcv.1, by change j ≤ 342; omega, htc.1, htc.2.1⟩
          have huniv : ∀ (x : Item), tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = j →
              wt tbl t (mkRP r fn fd) x = if x.size ≤ t then (r.un : ℝ) / r.ud else (r.vn : ℝ) / r.vd := by
            intro x hbx hx_half hcls
            have hcs := tbl_WF.cls_spec hbx hx_half
            rw [hcls] at hcs
            have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 (by change j ≤ 342; omega) hcs.2.2.1 hcs.2.2.2
            rw [ite_eq_left hK_thr] at hwl
            exact hwl
          by_cases hbx_eq : bjn * r.xd = r.xn * bjd
          · have hbeq : Nat.beq (bjn * r.xd) (r.xn * bjd) = true := nat_beq_true hbx_eq
            rw [hbeq]; dsimp only
            obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd (SV * r.vn) r.vd bU aU hcp.1 hcp.2.1 hvd_pos hlast_c hdomU
            set p1 := pushInt1 Dint bjn bjd (SV * r.vn) r.vd bU aU
            have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
              (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
              hpw_cons
            have haG1_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd (SV * r.vn) r.vd bU aU hcp.1 hcp.2.1
              (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
            have haG1'_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hcp.1 hcp.2.1
              (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
            have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
              cs tailCls p1.1 p1.2 0 (pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU).2 true sA
              ((bjn : ℝ) / bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
              (fun c' hc' => hprops c' (by simp [hc']))
              (fun _ => ⟨fun hf => absurd hf (by simp),
                fun _ => ⟨fun c' hc' => by have := hpw_cons c' hc'; omega, ⟨_, hc_mem, hjrk, hct⟩⟩⟩)
              hlast1 hdom1 haG1'_pos
            refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he),
                    fun _ e he => ih.2.1 hrk903 e (pushIntCap_sub _ _ _ _ _ _ _ _ _ e he),
                    ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
            · rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x _ hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                have huvR : (r.un : ℝ) / r.ud ≤ (r.vn : ℝ) / r.vd := by
                  rw [div_le_div_iff₀ (by exact_mod_cast hud_pos) (by exact_mod_cast hvd_pos)]
                  exact_mod_cast huv_nat
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.vn : Nat) : ℝ) / ((r.vd : ℝ) * SV) := by
                  rw [Nat.cast_mul, show ((SV : ℝ) * r.vn) / ((r.vd : ℝ) * SV) = (r.vn : ℝ) / r.vd by
                    have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                    field_simp]
                  rw [hwt]; split_ifs <;> [exact huvR; exact le_rfl]
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
              · exact ih.2.2.2.2.1 c' hc''
            · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
              rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x hxt hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                rw [ite_eq_left hxt] at hwt
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.un : Nat) : ℝ) / ((r.ud : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwt]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
                rcases pushIntCap_spec r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hypos hcp.1 hcp.2.1 hud_pos hlast_c hdomU
                    x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
              · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
          · have hbeq : Nat.beq (bjn * r.xd) (r.xn * bjd) = false := nat_beq_false hbx_eq
            rw [hbeq]; dsimp only
            have hbx_lt_R : (bjn : ℝ) / bjd < (r.xn : ℝ) / r.xd :=
              lt_of_le_of_ne htc.2.2.1 (fun heq => hbx_eq (by
                have := (div_eq_div_iff (by exact_mod_cast hcp.2.1.ne') (by exact_mod_cast hxpos.ne')).1 heq
                exact_mod_cast this))
            have hxn_pos : 0 < r.xn := by
              by_contra hxn0
              have hxnz : r.xn = 0 := by omega
              have : (bjn : ℝ) / bjd ≤ 0 := by simpa [hxnz] using htc.2.2.1
              have : (0 : ℝ) < (bjn : ℝ) / bjd := div_pos (by exact_mod_cast hcp.1) (by exact_mod_cast hcp.2.1)
              linarith
            obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd (SV * r.un) r.ud bU aU hcp.1 hcp.2.1 hud_pos hlast_c hdomU
            set p1 := pushInt1 Dint bjn bjd (SV * r.un) r.ud bU aU
            obtain ⟨hdom2, hcov2⟩ := pushInt1_spec Dint r.xn r.xd (SV * r.vn) r.vd p1.1 p1.2 hxn_pos hxpos hvd_pos hbx_lt_R.le hdom1
            set p2 := pushInt1 Dint r.xn r.xd (SV * r.vn) r.vd p1.1 p1.2
            have hlast2 := afterLastS_of_le_ub hrows hcv (le_trans ht_lo.le htc.2.1) (cs ++ tailCls)
              (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
              hpw_cons
            have haG1'_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hcp.1 hcp.2.1
              (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
            have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
              cs tailCls p2.1 p2.2 0 (pushIntCap r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU).2 true sA
              ((r.xn : ℝ) / r.xd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
              (fun c' hc' => hprops c' (by simp [hc']))
              (fun _ => ⟨fun hf => absurd hf (by simp),
                fun _ => ⟨fun c' hc' => by have := hpw_cons c' hc'; omega, ⟨_, hc_mem, hjrk, hct⟩⟩⟩)
              hlast2 hdom2 haG1'_pos
            refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e (pushInt1_sub _ _ _ _ _ _ _ e he)),
                    fun _ e he => ih.2.1 hrk903 e (pushIntCap_sub _ _ _ _ _ _ _ _ _ e he),
                    ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
            · rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x _ hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                by_cases hxt : x.size ≤ t
                · rw [ite_eq_left hxt] at hwt
                  have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.un : Nat) : ℝ) / ((r.ud : ℝ) * SV) := by
                    rw [Nat.cast_mul, hwt]
                    have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                    field_simp; rfl
                  have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                  rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨e, ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he), a, b, d1, d2⟩
                · rw [ite_eq_right hxt] at hwt
                  have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.vn : Nat) : ℝ) / ((r.vd : ℝ) * SV) := by
                    rw [Nat.cast_mul, hwt]
                    have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                    field_simp; rfl
                  have hxgt : (r.xn : ℝ) / r.xd < x.size := lt_trans ht_lo (not_le.1 hxt)
                  rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                  · exact Or.inl h1
                  · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
              · exact ih.2.2.2.2.1 c' hc''
            · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
              rcases List.mem_cons.1 hc' with rfl | hc''
              · intro x hxt hbx hx_half hcls
                have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
                have hwt := huniv x hbx hx_half hcls
                rw [ite_eq_left hxt] at hwt
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * r.un : Nat) : ℝ) / ((r.ud : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwt]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
                rcases pushIntCap_spec r.yn r.yd Dint bjn bjd (SV * r.un) r.ud bU aU hypos hcp.1 hcp.2.1 hud_pos hlast_c hdomU
                    x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
              · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
        · have hbl342 : Nat.ble r.k 342 = false := by
            cases hb : Nat.ble r.k 342
            · rfl
            · exact absurd (Nat.ble_eq.mp hb) h342
          rw [hbl342]; dsimp only
          obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd num M bU aU hcp.1 hcp.2.1 hM_pos hlast_c hdomU
          set p1 := pushInt1 Dint bjn bjd num M bU aU
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have haG1'_pos := pushIntCap_pos r.yn r.yd Dint bjn bjd num M bU aU hcp.1 hcp.2.1
            (fun e he => let h := hdomU.1 e he; ⟨h.1, h.2.1⟩)
          have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p1.1 p1.2 0 (pushIntCap r.yn r.yd Dint bjn bjd num M bU aU).2 true sA
            ((bjn : ℝ) / bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc']))
            (fun _ => ⟨fun hf => absurd hf (by simp),
              fun _ => ⟨fun c' hc' => by have := hpw_cons c' hc'; omega, ⟨_, hc_mem, hjrk, hct⟩⟩⟩)
            hlast1 hdom1 haG1'_pos
          have hnot_thr : ¬ tbl.IsThr t j := fun h => by have : j ≤ 342 := h.2.1; omega
          have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he),
                  fun _ e he => ih.2.1 hrk903 e (pushIntCap_sub _ _ _ _ _ _ _ _ _ e he),
                  ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x _ hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
              have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
                rw [hwt]; exact hc_other_bound wUse hwu_eq
              have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
              rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
            · exact ih.2.2.2.2.1 c' hc''
          · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
            rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x hxt hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
              have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
                rw [hwt]; exact hc_other_bound wUse hwu_eq
              have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
              have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
              rcases pushIntCap_spec r.yn r.yd Dint bjn bjd num M bU aU hypos hcp.1 hcp.2.1 hM_pos hlast_c hdomU
                  x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
            · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
      · have heq : Nat.beq j r.k = false := nat_beq_false hjrk
        rw [heq]; dsimp only
        have hgap_sK_true : r.k ≤ 983 → sK = true := by
          intro hrk
          cases hsK_v : sK
          · obtain ⟨_, _, cK, hcK, hKeq⟩ := (hsK_rel hrk).1 hsK_v
            rcases List.mem_cons.1 hcK with rfl | hcK'
            · dsimp only at hKeq; exact absurd hKeq hjrk
            · have := hpw_cons cK hcK'; omega
          · rfl
        have hsK_next : r.k ≤ 983 →
            (sK = false → bG = bU ∧ aG = aU ∧ ∃ cK ∈ cs ++ tailCls, cK.j = r.k) ∧
            (sK = true → (∀ c' ∈ cs ++ tailCls, c'.j < r.k) ∧
              ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true) := by
          intro hrk
          have hst := hgap_sK_true hrk
          have h0 := (hsK_rel hrk).2 hst
          refine ⟨fun hf => absurd hst (by simp [hf]),
                  fun _ => ⟨fun c' hc' => h0.1 c' (by simp [hc']), h0.2⟩⟩
        have hgap_vacuous : ∀ hrk : r.k ≤ 983, sK = true → GapClassCoveredInt r t fn fd Dint aG j := by
          intro hrk hst x hxt hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hj_lt : j < r.k := ((hsK_rel hrk).2 hst).1 ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ (by simp)
          obtain ⟨cK, hcK, hKeq, hKthr⟩ := ((hsK_rel hrk).2 hst).2
          have hKcv := hcv_blk cK hcK
          have hKp := initClassValid_pos hrows hKcv
          unfold checkThrClass at hKthr
          simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
          have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
            rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
            exact_mod_cast hKthr.1.2
          have hle_b : tbl.ub r.k ≤ tbl.b j := by
            unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change r.k - 1 ≤ 983; omega)
          linarith [hcs.2.2.1]
        by_cases hanc_match : 0 < r.anc ∧ j = r.anc
        · have hanc_b : (Nat.blt 0 r.anc && Nat.beq j r.anc) = true := by
            simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
            exact hanc_match
          have hca : checkAncClass r ⟨j, bjn, bjd, ubn, ubd, dn, dd, M, P, Q⟩ = true := hprops_c.2.2 hanc_match
          rw [hanc_b, hca]; dsimp only
          have hj342 : j ≤ 342 := by have := (hanc_facts hanc_match.1).2.1; omega
          have haf := chkAncClass_facts hrows r hcv hca hj342 hxpos hypos hwd_pos hw_le
          dsimp only at haf
          set gn := r.yd * ubd - r.yn * ubd - ubn * r.yd
          set gd := r.yd * ubd
          set bnNum := (r.wd - r.wn) * (gn * bjd - bjn * gd)
          set bnDen := r.wd * gd * bjd
          set ancD := (dd + dn) * bnDen
          set lowN := dd * bnDen - dn * bnNum
          set hiN := dd * bnDen + dd * bnNum
          obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd (SV * lowN) ancD bU aU hcp.1 hcp.2.1 haf.2.2.1 hlast_c hdomU
          set p1 := pushInt1 Dint bjn bjd (SV * lowN) ancD bU aU
          have hb_lt_g : (bjn : ℝ) / bjd < (gn : ℝ) / gd := by
            rw [hcp.2.2.2.2.1, ← haf.2.2.2.2.2.1]; exact haf.2.2.2.2.1
          obtain ⟨hdom2, hcov2⟩ := pushInt1_spec Dint gn gd (SV * hiN) ancD p1.1 p1.2 haf.1 haf.2.1 haf.2.2.1 hb_lt_g.le hdom1
          set p2 := pushInt1 Dint gn gd (SV * hiN) ancD p1.1 p1.2
          have hlast2 := afterLastS_of_le_ub hrows hcv haf.2.2.2.2.2.2.1.le (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p2.1 p2.2 bG aG sK true ((gn : ℝ) / gd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc']))
            (fun hrk =>
              let hst := hgap_sK_true hrk
              let h0 := (hsK_rel hrk).2 hst
              ⟨fun hf => absurd hst (by simp [hf]), fun _ => ⟨fun c' hc' => h0.1 c' (by simp [hc']), h0.2⟩⟩)
            hlast2 hdom2 haG_pos
          refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e (pushInt1_sub _ _ _ _ _ _ _ e he)),
                  fun hrk e he => ih.2.1 hrk e he,
                  ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x _ hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi hjrk
              have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 hj342 hcs.2.2.1 hcs.2.2.2
              have hanc_eq : (mkRP r fn fd).anc = some j := by
                unfold mkRP; simp [hanc_match.1, hanc_match.2]
              rw [ite_eq_right hnot_thr, ite_eq_left hanc_eq] at hwl
              have hancG_eq : tbl.ancG (mkRP r fn fd).y j = (gn : ℝ) / gd := haf.2.2.2.2.2.1
              have hzA_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w j = (lowN : ℝ) / ancD := haf.2.2.2.2.2.2.2.1
              have hzAB_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w j +
                  tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w j = (hiN : ℝ) / ancD := haf.2.2.2.2.2.2.2.2
              rw [hancG_eq, hzA_eq] at hwl
              by_cases hxg : (gn : ℝ) / gd < x.size
              · rw [ite_eq_left hxg, show (lowN : ℝ) / ancD + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w j =
                    tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w j + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w j by
                    rw [hzA_eq], hzAB_eq] at hwl
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * hiN : Nat) : ℝ) / ((ancD : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwl]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxg hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
              · rw [ite_eq_right hxg, add_zero] at hwl
                have hwx : wt tbl t (mkRP r fn fd) x ≤ ((SV * lowN : Nat) : ℝ) / ((ancD : ℝ) * SV) := by
                  rw [Nat.cast_mul, hwl]
                  have : (SV : ℝ) ≠ 0 := by exact_mod_cast SV_pos.ne'
                  field_simp; rfl
                have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
                rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
                · exact Or.inl h1
                · exact Or.inr ⟨e, ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he), a, b, d1, d2⟩
            · exact ih.2.2.2.2.1 c' hc''
          · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
            rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x hxt hbx hx_half hcls
              rcases hgap_vacuous hrk (hgap_sK_true hrk) x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
            · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''
        · have hanc_b : (Nat.blt 0 r.anc && Nat.beq j r.anc) = false := by
            cases h1 : Nat.blt 0 r.anc <;> cases h2 : Nat.beq j r.anc
            · rfl
            · rfl
            · rfl
            · exact absurd ⟨Nat.ble_eq.mp h1, Nat.eq_of_beq_eq_true h2⟩ hanc_match
          rw [hanc_b]; dsimp only
          obtain ⟨hdom1, hcov1⟩ := pushInt1_spec Dint bjn bjd num M bU aU hcp.1 hcp.2.1 hM_pos hlast_c hdomU
          set p1 := pushInt1 Dint bjn bjd num M bU aU
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p1.1 p1.2 bG aG sK sA ((bjn : ℝ) / bjd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc']))
            (fun hrk =>
              let hst := hgap_sK_true hrk
              let h0 := (hsK_rel hrk).2 hst
              ⟨fun hf => absurd hst (by simp [hf]), fun _ => ⟨fun c' hc' => h0.1 c' (by simp [hc']), h0.2⟩⟩)
            hlast1 hdom1 haG_pos
          refine ⟨fun e he => ih.1 e (pushInt1_sub _ _ _ _ _ _ _ e he),
                  fun hrk e he => ih.2.1 hrk e he,
                  ih.2.2.1, ih.2.2.2.1, fun c' hc' => ?_, fun hrk => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x _ hbx hx_half hcls
              have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
              have hnot_thr := not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 hrk_le904 hxpos hypos ht_lo ht_hi hjrk
              have hnot_anc : (mkRP r fn fd).anc ≠ some j := by
                intro ha; unfold mkRP at ha
                split_ifs at ha with hanc0
                simp only [Option.some.injEq] at ha; exact hanc_match ⟨hanc0, ha.symm⟩
              have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
              have hwx : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((M : ℝ) * SV) := by
                rw [hwt]; exact hc_other_bound wUse hwu_eq
              have hxgt : (bjn : ℝ) / bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
              rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
            · exact ih.2.2.2.2.1 c' hc''
          · refine ⟨(ih.2.2.2.2.2 hrk).1, (ih.2.2.2.2.2 hrk).2.1, fun c' hc' => ?_⟩
            rcases List.mem_cons.1 hc' with rfl | hc''
            · intro x hxt hbx hx_half hcls
              rcases hgap_vacuous hrk (hgap_sK_true hrk) x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
            · exact (ih.2.2.2.2.2 hrk).2.2 c' hc''

lemma scanBlocksInt_sound_aux (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dint : Nat)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 983 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c)
    (hprops_blk : ∀ c ∈ flatCls st.blocks,
      (r.k < c.j → c.bjn * r.yd < r.yn * c.bjd) ∧
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) :
    ∀ (blocks : List (Nat × List ClassSt)) (bU : Nat) (aU : List (Nat × Nat × Nat))
      (bG : Nat) (aG : List (Nat × Nat × Nat)) (sK sA : Bool) (lastS : ℝ),
    (∀ c ∈ flatCls blocks, c ∈ flatCls st.blocks) →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    (r.k ≤ 983 →
      (sK = false → bG = bU ∧ aG = aU ∧ ∃ cK ∈ flatCls blocks, cK.j = r.k) ∧
      (sK = true → (∀ c ∈ flatCls blocks, c.j < r.k) ∧
        ∃ cK ∈ flatCls st.blocks, cK.j = r.k ∧ checkThrClass r cK = true)) →
    AfterLastS lastS (flatCls blocks) →
    DomInt lastS bU aU →
    (∀ e ∈ aG, 0 < e.1 ∧ 0 < e.2.1) →
    let wLo := (SV * r.wn) / r.wd
    let wHi := (SV * r.wn + r.wd - 1) / r.wd
    let res := scanBlocksInt r wLo wHi Dint blocks bU aU bG aG sK sA
    (∀ e ∈ aU, e ∈ res.2.2.1) ∧
    (r.k ≤ 983 → ∀ e ∈ aG, e ∈ res.2.2.2) ∧
    (∀ e ∈ res.2.2.1, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ e ∈ res.2.2.2, 0 < e.1 ∧ 0 < e.2.1) ∧
    (∀ c ∈ flatCls blocks, ClassCoveredInt r t fn fd Dint res.2.2.1 c.j) ∧
    (∀ x : Item, x.size < 1 - t → 1 / 2 < x.size →
      wt tbl t (mkRP r fn fd) x ≤ ((Dint : ℝ) / SV) * x.size ∨
      ∃ e ∈ res.2.2.1, 0 < e.1 ∧ 0 < e.2.1 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dint : ℝ) / SV) * x.size ≤ (e.2.2 : ℝ) / SV) ∧
    (r.k ≤ 983 → ∀ c ∈ flatCls blocks, GapClassCoveredInt r t fn fd Dint res.2.2.2 c.j)
  | [], bU, aU, bG, aG, sK, sA, lastS, _, _, _, hlast, hdomU, haG_pos => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨_, _, _, _, hwd_pos, _, _, _, _, _, _, hw_le, _, _, _, _⟩
    dsimp only [scanBlocksInt, flatCls]
    set wHi := (SV * r.wn + r.wd - 1) / r.wd
    have hp1 := pushInt1_spec Dint 1 2 wHi 1 bU aU (by omega) (by omega) (by omega) (by simpa using hlast.1) hdomU
    set aU' := (pushInt1 Dint 1 2 wHi 1 bU aU).2
    have hwu := w_int_upper_sound 0 1 r.wn r.wd hwd_pos hw_le
    dsimp only at hwu
    refine ⟨?_, ?_, ?_, ?_, fun _ hc => by simp at hc, ?_, fun _ _ hc => by simp at hc⟩
    · intro e he; rw [List.mem_reverse]; exact pushInt1_sub _ _ _ _ _ _ _ e he
    · intro _ e he; rwa [List.mem_reverse]
    · intro e he; rw [List.mem_reverse] at he; have h := hp1.1.1 e he; exact ⟨h.1, h.2.1⟩
    · intro e he; rw [List.mem_reverse] at he; exact haG_pos e he
    · intro x hxt hhalf
      have hwt := Table.WF.wt_huge (τ := tbl) t (mkRP r fn fd) hhalf
      have hcw : chargeOf t ((r.wn : ℝ) / r.wd) x.size = (r.wn : ℝ) / r.wd := by
        unfold chargeOf
        rw [ite_eq_left hhalf, ite_eq_right (not_le.2 hxt)]
      have hwx : wt tbl t (mkRP r fn fd) x ≤ (wHi : ℝ) / ((1 : Nat) * SV) := by
        rw [hwt, show (mkRP r fn fd).w = (r.wn : ℝ) / r.wd by rfl, hcw]
        simpa using hwu.2.1
      have hxgt : ((1 : Nat) : ℝ) / (2 : Nat) < x.size := by simpa using hhalf
      rcases hp1.2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hwx with h1 | ⟨e, he, a, b, c1, d1⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_reverse.2 he, a, b, c1, d1⟩
  | (minJ, cs) :: rest, bU, aU, bG, aG, sK, sA, lastS, hmem, hpw, hsK_rel, hlast, hdomU, haG_pos => by
    dsimp only [scanBlocksInt]
    rw [flatCls, List.flatMap_cons] at hmem hpw hsK_rel hlast ⊢
    dsimp only at hmem hpw hsK_rel hlast ⊢
    rw [List.map_append] at hpw
    have hb := scanBlockInt_sound hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
      cs (flatCls rest) bU aU bG aG sK sA lastS
      (fun c hc => hmem c (List.mem_append_left _ hc))
      (fun c hc => hmem c (List.mem_append_right _ hc))
      hpw
      (fun c hc => hprops_blk c (hmem c (List.mem_append_left _ hc)))
      hsK_rel hlast hdomU haG_pos
    set rb := scanBlockInt r ((SV * r.wn) / r.wd) ((SV * r.wn + r.wd - 1) / r.wd) Dint cs bU aU bG aG sK sA
    obtain ⟨lastS', hlast', hdom'⟩ := hb.2.2.2.1
    have hp_rest : ((flatCls rest).map (·.j)).Pairwise (· > ·) :=
      (List.pairwise_append.1 hpw).2.1
    have ih := scanBlocksInt_sound_aux hrows hinv r Dint hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk hprops_blk
      rest rb.2.2.1 rb.2.2.2.1 rb.2.2.2.2.1 rb.2.2.2.2.2 rb.1 rb.2.1 lastS'
      (fun c hc => hmem c (List.mem_append_right _ hc)) hp_rest (fun hrk => ⟨(hb.2.2.2.2.2 hrk).1, (hb.2.2.2.2.2 hrk).2.1⟩)
      hlast' hdom' hb.2.2.1
    refine ⟨fun e he => ih.1 e (hb.1 e he),
            fun hrk e he => ih.2.1 hrk e (hb.2.1 hrk e he),
            ih.2.2.1, ih.2.2.2.1, fun c hc => ?_, ih.2.2.2.2.2.1, fun hrk c hc => ?_⟩
    · rw [List.mem_append] at hc
      rcases hc with hcs | hrest
      · intro x hxt hbx hx_half hcls
        rcases hb.2.2.2.2.1 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨e, ih.1 e he, a, b, d1, d2⟩
      · exact ih.2.2.2.2.1 c hrest
    · rw [List.mem_append] at hc
      rcases hc with hcs | hrest
      · intro x hxt hbx hx_half hcls
        rcases (hb.2.2.2.2.2 hrk).2.2 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, d1, d2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨e, ih.2.1 hrk e he, a, b, d1, d2⟩
      · exact ih.2.2.2.2.2.2 hrk c hrest

end C94.Cert
