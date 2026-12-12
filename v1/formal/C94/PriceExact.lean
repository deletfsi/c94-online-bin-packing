-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceBlocks

@[expose] public section
namespace C94.Cert
set_option maxRecDepth 200000
set_option Elab.async false
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

lemma scanUnitExCls_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd wLo wHi swLo swHi Dlo : Nat) (hDd : 0 < Dd)
    (hwLo : wLo = (SV * r.wn) / r.wd) (hwHi : wHi = (SV * r.wn + r.wd - 1) / r.wd)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) (hDlo : Dlo = (SV * Dn) / Dd)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 983 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c) :
    ∀ (cs tailCls : List ClassSt) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ cs, c ∈ flatCls st.blocks) →
    (∀ c ∈ tailCls, c ∈ flatCls st.blocks) →
    ((cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·)) →
    (∀ c ∈ cs,
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) →
    AfterLastS lastS (cs ++ tailCls) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanUnitExCls r Dn Dd wLo wHi swLo swHi Dlo cs accSt
    (∀ e ∈ accSt.2.2, e ∈ res.2.2) ∧
    (∃ lastS', AfterLastS lastS' tailCls ∧ DomEx lastS' res.1 res.2.1 res.2.2) ∧
    (∀ c ∈ cs, ClassCoveredEx r t fn fd Dn Dd res.2.2 c.j)
  | [], tailCls, ⟨bN, bD, acc⟩, lastS, _, _, _, _, hlast, hdom => by
    exact ⟨fun _ h => h, ⟨lastS, hlast, hdom⟩, fun _ hc => by cases hc⟩
  | c :: cs, tailCls, ⟨bN, bD, acc⟩, lastS, hmem_cs, hmem_tail, hpw, hprops, hlast, hdom => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, _, _, _, _, huv_nat, _, hw_le, _, _, hrk_range, hanc_facts⟩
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
    have hc_other_ex : ∀ (x : Item), ¬ tbl.IsThr t c.j → (mkRP r fn fd).anc ≠ some c.j →
        tbl.b c.j < x.size → x.size ≤ tbl.ub c.j →
        wt tbl t (mkRP r fn fd) x =
          ((c.P * (r.wd - r.wn) + c.Q * r.wn : Nat) : ℝ) / (c.M * r.wd) := by
      intro x hnt hna hbx hxub
      rw [class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnt hna hbx hxub]
      push_cast [Nat.cast_sub hw_le]
      have : (r.wd : ℝ) ≠ 0 := by exact_mod_cast hwd_pos.ne'
      have : (c.M : ℝ) ≠ 0 := by exact_mod_cast hcv.2.2.2.2.2.1.ne'
      field_simp
    have hMwd_pos : 0 < c.M * r.wd := Nat.mul_pos hcv.2.2.2.2.2.1 hwd_pos
    dsimp only [scanUnitExCls]
    by_cases hthr_match : c.j = r.k ∧ r.k ≤ 342
    · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = true := by
        simp [nat_beq_true hthr_match.1, Nat.ble_eq.mpr hthr_match.2]
      rw [hbl]; dsimp only
      have hct := hprops_c.1 hthr_match.1
      have htc := chkThrClass_facts hrows r hcv hct ht_lo ht_hi hxpos hypos hud_pos hvd_pos hwd_pos hw_le
      have hK_thr : tbl.IsThr t c.j := ⟨hcv.1, by change c.j ≤ 342; omega, htc.1, htc.2.1⟩
      have huniv : ∀ (x : Item), tbl.b tbl.M < x.size → x.size ≤ 1 / 2 → tbl.cls x.size = c.j →
          wt tbl t (mkRP r fn fd) x = if x.size ≤ t then (r.un : ℝ) / r.ud else (r.vn : ℝ) / r.vd := by
        intro x hbx hx_half hcls
        have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
        have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 (by change c.j ≤ 342; omega) hcs.2.2.1 hcs.2.2.2
        rw [ite_eq_left hK_thr] at hwl; exact hwl
      by_cases hbx_eq : c.bjn * r.xd = r.xn * c.bjd
      · have hbeq : Nat.beq (c.bjn * r.xd) (r.xn * c.bjd) = true := nat_beq_true hbx_eq
        rw [hbeq]; dsimp only
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd r.vn r.vd bN bD acc
          (by omega) hDd hcp.1 hcp.2.1 hvd_pos hlast_c hdom
        set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd r.vn r.vd (bN, bD, acc)
        have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
          (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
          hpw_cons
        have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
          hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
          cs tailCls p1 ((c.bjn : ℝ) / c.bjd)
          (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hx1t hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwt := huniv x hbx hx_half hcls
          have huvR : (r.un : ℝ) / r.ud ≤ (r.vn : ℝ) / r.vd := by
            rw [div_le_div_iff₀ (by exact_mod_cast hud_pos) (by exact_mod_cast hvd_pos)]
            exact_mod_cast huv_nat
          have hwx : wt tbl t (mkRP r fn fd) x ≤ (r.vn : ℝ) / r.vd := by
            rw [hwt]; split_ifs <;> [exact huvR; exact le_rfl]
          have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
          have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
            simp only [Nat.cast_one, div_one]; exact x.le_one
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap hwx with h1 | ⟨e, he, a, b, c1, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
      · have hbeq : Nat.beq (c.bjn * r.xd) (r.xn * c.bjd) = false := nat_beq_false hbx_eq
        rw [hbeq]; dsimp only
        have hbx_lt_R : (c.bjn : ℝ) / c.bjd < (r.xn : ℝ) / r.xd :=
          lt_of_le_of_ne htc.2.2.1 (fun heq => hbx_eq (by
            have := (div_eq_div_iff (by exact_mod_cast hcp.2.1.ne') (by exact_mod_cast hxpos.ne')).1 heq
            exact_mod_cast this))
        have hxn_pos : 0 < r.xn := by
          by_contra hxn0
          have hxnz : r.xn = 0 := by omega
          have : (0 : ℝ) < (c.bjn : ℝ) / c.bjd := div_pos (by exact_mod_cast hcp.1) (by exact_mod_cast hcp.2.1)
          have : (r.xn : ℝ) / r.xd = 0 := by simp [hxnz]
          linarith
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd r.un r.ud bN bD acc
          (by omega) hDd hcp.1 hcp.2.1 hud_pos hlast_c hdom
        set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd r.un r.ud (bN, bD, acc)
        obtain ⟨hdom2, hcov2⟩ := pushSurpEx_spec 1 1 Dn Dd r.xn r.xd r.vn r.vd p1.1 p1.2.1 p1.2.2
          (by omega) hDd hxn_pos hxpos hvd_pos hbx_lt_R.le hdom1
        set p2 := pushSurpEx 1 1 Dn Dd r.xn r.xd r.vn r.vd p1
        have hlast2 := afterLastS_of_le_ub hrows hcv (le_trans ht_lo.le htc.2.1) (cs ++ tailCls)
          (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
          hpw_cons
        have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
          hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
          cs tailCls p2 ((r.xn : ℝ) / r.xd)
          (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast2 hdom2
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he)),
                ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hx1t hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwt := huniv x hbx hx_half hcls
          have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
            simp only [Nat.cast_one, div_one]; exact x.le_one
          by_cases hxt : x.size ≤ t
          · rw [ite_eq_left hxt] at hwt
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwt]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), a, b, c1, d1, d2⟩
          · rw [ite_eq_right hxt] at hwt
            have hxgt : (r.xn : ℝ) / r.xd < x.size := lt_trans ht_lo (not_le.1 hxt)
            rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwt]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
    · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = false := by
        cases h1 : Nat.beq c.j r.k <;> cases h2 : Nat.ble r.k 342
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.ble_eq.mp h2⟩ hthr_match
      rw [hbl]; dsimp only
      have hnot_thr : ¬ tbl.IsThr t c.j := by
        by_cases hjk : c.j = r.k
        · intro ht'; have : c.j ≤ 342 := ht'.2.1; exact absurd (by omega : r.k ≤ 342) (fun h => hthr_match ⟨hjk, h⟩)
        · exact not_isThr_of_ne_k hrows hcv_blk hk_ex hk904 (by rcases hrk_range with h904 | ⟨_, hle⟩ <;> omega) hxpos hypos ht_lo ht_hi hjk
      by_cases hanc_match : 0 < r.anc ∧ c.j = r.anc
      · have hanc_b : (Nat.blt 0 r.anc && Nat.beq c.j r.anc) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
          exact hanc_match
        rw [hanc_b]; dsimp only
        have hca := hprops_c.2 hanc_match
        have hj342 : c.j ≤ 342 := by have := (hanc_facts hanc_match.1).2.1; omega
        have haf := chkAncClass_facts hrows r hcv hca hj342 hxpos hypos hwd_pos hw_le
        dsimp only at haf
        set gn := r.yd * c.ubd - r.yn * c.ubd - c.ubn * r.yd
        set gd := r.yd * c.ubd
        set bnNum := (r.wd - r.wn) * (gn * c.bjd - c.bjn * gd)
        set bnDen := r.wd * gd * c.bjd
        set ancD := (c.dd + c.dn) * bnDen
        set lowN := c.dd * bnDen - c.dn * bnNum
        set hiN := c.dd * bnDen + c.dd * bnNum
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd lowN ancD bN bD acc
          (by omega) hDd hcp.1 hcp.2.1 haf.2.2.1 hlast_c hdom
        set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd lowN ancD (bN, bD, acc)
        have hb_lt_g : (c.bjn : ℝ) / c.bjd < (gn : ℝ) / gd := by
          rw [hcp.2.2.2.2.1, ← haf.2.2.2.2.2.1]; exact haf.2.2.2.2.1
        obtain ⟨hdom2, hcov2⟩ := pushSurpEx_spec 1 1 Dn Dd gn gd hiN ancD p1.1 p1.2.1 p1.2.2
          (by omega) hDd haf.1 haf.2.1 haf.2.2.1 hb_lt_g.le hdom1
        set p2 := pushSurpEx 1 1 Dn Dd gn gd hiN ancD p1
        have hlast2 := afterLastS_of_le_ub hrows hcv haf.2.2.2.2.2.2.1.le (cs ++ tailCls)
          (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
          hpw_cons
        have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
          hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
          cs tailCls p2 ((gn : ℝ) / gd)
          (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast2 hdom2
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he)),
                ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hx1t hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 hj342 hcs.2.2.1 hcs.2.2.2
          have hanc_eq : (mkRP r fn fd).anc = some c.j := by
            unfold mkRP; simp [hanc_match.1, hanc_match.2]
          rw [ite_eq_right hnot_thr, ite_eq_left hanc_eq] at hwl
          have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
            simp only [Nat.cast_one, div_one]; exact x.le_one
          have hancG_eq : tbl.ancG (mkRP r fn fd).y c.j = (gn : ℝ) / gd := haf.2.2.2.2.2.1
          have hzA_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w c.j = (lowN : ℝ) / ancD := haf.2.2.2.2.2.2.2.1
          have hzAB_eq : tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w c.j +
              tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w c.j = (hiN : ℝ) / ancD := haf.2.2.2.2.2.2.2.2
          rw [hancG_eq, hzA_eq] at hwl
          by_cases hxg : (gn : ℝ) / gd < x.size
          · rw [ite_eq_left hxg, show (lowN : ℝ) / ancD + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w c.j =
                tbl.zA (mkRP r fn fd).y (mkRP r fn fd).w c.j + tbl.ancB (mkRP r fn fd).y (mkRP r fn fd).w c.j by
                rw [hzA_eq], hzAB_eq] at hwl
            rcases hcov2 x.size (wt tbl t (mkRP r fn fd) x) hxg hx_cap (by rw [hwl]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
          · rw [ite_eq_right hxg, add_zero] at hwl
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwl]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
      · have hanc_b : (Nat.blt 0 r.anc && Nat.beq c.j r.anc) = false := by
          cases h1 : Nat.blt 0 r.anc <;> cases h2 : Nat.beq c.j r.anc
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨Nat.ble_eq.mp h1, Nat.eq_of_beq_eq_true h2⟩ hanc_match
        rw [hanc_b]; dsimp +zetaHave only
        set num := unitExNum c wLo wHi swLo swHi
        by_cases hskip : num * c.bjd ≤ c.M * Dlo * c.bjn
        · have hbl_skip : Nat.ble (num * c.bjd) (c.M * Dlo * c.bjn) = true := Nat.ble_eq.mpr hskip
          rw [hbl_skip]; dsimp only
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
            hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls (bN, bD, acc) ((c.bjn : ℝ) / c.bjd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc'])) hlast1 (domEx_mono hdom hlast_c)
          refine ⟨ih.1, ih.2.1, fun c' hc' => ?_⟩
          rcases List.mem_cons.1 hc' with hc_eq | hc''
          · rw [hc_eq]
            intro x _ hbx hx_half hcls
            have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
            have hnot_anc : (mkRP r fn fd).anc ≠ some c.j := by
              intro ha; unfold mkRP at ha
              split_ifs at ha with hanc0
              simp only [Option.some.injEq] at ha; exact hanc_match ⟨hanc0, ha.symm⟩
            have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
            have hwu_le := (wLo_wHi_le_SV r.wn r.wd hwd_pos hw_le).2
            have hnum_eq : num =
                c.P * (SV - match Nat.ble c.P c.Q with | true => wHi | false => wLo) +
                c.Q * (match Nat.ble c.P c.Q with | true => wHi | false => wLo) := by
              dsimp only [num, unitExNum]
              cases h1 : Nat.beq c.P c.Q <;> cases h2 : Nat.ble c.P c.Q <;> dsimp only
              · rw [hswLo]
              · rw [hswHi]
              · exact absurd (Nat.ble_eq.mpr (le_of_eq (Nat.eq_of_beq_eq_true h1))) (by simp [h2])
              · have heq := Nat.eq_of_beq_eq_true h1
                rw [heq, show c.Q * SV = c.Q * (SV - wHi) + c.Q * wHi by
                  rw [← Nat.mul_add, Nat.sub_add_cancel (hwHi ▸ hwu_le)]]
            have hwu := w_int_upper_sound c.P c.Q r.wn r.wd hwd_pos hw_le
            dsimp only at hwu
            have hM_pos : 0 < c.M := hcv.2.2.2.2.2.1
            have hMR : (0 : ℝ) < c.M := by exact_mod_cast hM_pos
            have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
            have hbjdR : (0 : ℝ) < c.bjd := by exact_mod_cast hcp.2.1
            have hDdR : (0 : ℝ) < Dd := by exact_mod_cast hDd
            have hwx_num : wt tbl t (mkRP r fn fd) x ≤ (num : ℝ) / ((c.M : ℝ) * SV) := by
              rw [hwt]
              have hdiv_M : ((c.P : ℝ) * (1 - (r.wn : ℝ) / r.wd) + (c.Q : ℝ) * ((r.wn : ℝ) / r.wd)) / c.M ≤
                  (num : ℝ) / ((c.M : ℝ) * SV) := by
                rw [hnum_eq, hwLo, hwHi, mul_comm (c.M : ℝ) SV, ← div_div]
                have h2 := hwu.2.2
                cases hb_pq : Nat.ble c.P c.Q <;> simp only [hb_pq, ↓reduceIte] at h2 ⊢ <;>
                  exact div_le_div_of_nonneg_right h2 hMR.le
              exact hdiv_M
            have hskipR : (num : ℝ) / ((c.M : ℝ) * SV) ≤ ((Dlo : ℝ) / SV) * ((c.bjn : ℝ) / c.bjd) := by
              have hcast : ((num * c.bjd : Nat) : ℝ) ≤ (c.M * Dlo * c.bjn : Nat) := by exact_mod_cast hskip
              push_cast at hcast
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hMR hSVR) (mul_pos hSVR hbjdR)]
              have hcast' : (num : ℝ) * (SV * c.bjd) = (num * c.bjd) * SV := by ring
              have hcast'' : (Dlo : ℝ) * c.bjn * (c.M * SV) = (c.M * Dlo * c.bjn) * SV := by ring
              rw [hcast', hcast'']
              exact mul_le_mul_of_nonneg_right hcast hSVR.le
            have hDlo_le : (Dlo : ℝ) / SV ≤ (Dn : ℝ) / Dd := by
              have hdiv : Dlo * Dd ≤ SV * Dn := by rw [hDlo]; exact Nat.div_mul_le_self _ _
              have hcast : ((Dlo * Dd : Nat) : ℝ) ≤ (SV * Dn : Nat) := by exact_mod_cast hdiv
              push_cast at hcast
              rw [div_le_div_iff₀ hSVR hDdR]; linarith
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            have hb_nn : 0 ≤ (c.bjn : ℝ) / c.bjd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            have hDn_nn : 0 ≤ (Dn : ℝ) / Dd := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            left
            calc wt tbl t (mkRP r fn fd) x
                ≤ (num : ℝ) / ((c.M : ℝ) * SV) := hwx_num
              _ ≤ ((Dlo : ℝ) / SV) * ((c.bjn : ℝ) / c.bjd) := hskipR
              _ ≤ ((Dn : ℝ) / Dd) * ((c.bjn : ℝ) / c.bjd) := mul_le_mul_of_nonneg_right hDlo_le hb_nn
              _ ≤ ((Dn : ℝ) / Dd) * x.size := mul_le_mul_of_nonneg_left hxgt.le hDn_nn
          · exact ih.2.2 c' hc''
        · have hbl_skip : Nat.ble (num * c.bjd) (c.M * Dlo * c.bjn) = false := by
            cases hb : Nat.ble (num * c.bjd) (c.M * Dlo * c.bjn)
            · rfl
            · exact absurd (Nat.ble_eq.mp hb) hskip
          rw [hbl_skip]; dsimp only
          obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec 1 1 Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn)
            (c.M * r.wd) bN bD acc (by omega) hDd hcp.1 hcp.2.1 hMwd_pos hlast_c hdom
          set p1 := pushSurpEx 1 1 Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn) (c.M * r.wd) (bN, bD, acc)
          have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
            (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
            hpw_cons
          have ih := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
            hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
            cs tailCls p1 ((c.bjn : ℝ) / c.bjd)
            (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
            (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
          refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
          rcases List.mem_cons.1 hc' with hc_eq | hc''
          · rw [hc_eq]
            intro x hx1t hbx hx_half hcls
            have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
            have hnot_anc : (mkRP r fn fd).anc ≠ some c.j := by
              intro ha; unfold mkRP at ha
              split_ifs at ha with hanc0
              simp only [Option.some.injEq] at ha; exact hanc_match ⟨hanc0, ha.symm⟩
            have hwt := hc_other_ex x hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
            have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
            have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
              simp only [Nat.cast_one, div_one]; exact x.le_one
            rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwt, Nat.cast_mul]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
          · exact ih.2.2 c' hc''

lemma scanUnitExBlocks_sound_aux (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd wLo wHi swLo swHi Dlo : Nat) (hDd : 0 < Dd)
    (hwLo : wLo = (SV * r.wn) / r.wd) (hwHi : wHi = (SV * r.wn + r.wd - 1) / r.wd)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) (hDlo : Dlo = (SV * Dn) / Dd)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : r.k ≤ 983 → ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c)
    (hprops_blk : ∀ c ∈ flatCls st.blocks,
      (c.j = r.k → checkThrClass r c = true) ∧
      (0 < r.anc ∧ c.j = r.anc → checkAncClass r c = true)) :
    ∀ (blocks : List (Nat × List ClassSt)) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ flatCls blocks, c ∈ flatCls st.blocks) →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    AfterLastS lastS (flatCls blocks) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo blocks accSt
    (∀ e ∈ accSt.2.2, e ∈ res) ∧
    (∀ e ∈ res, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ c ∈ flatCls blocks, ClassCoveredEx r t fn fd Dn Dd res c.j) ∧
    (∀ x : Item, x.size < 1 - t → 1 / 2 < x.size →
      wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
      ∃ e ∈ res, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2)
  | [], ⟨bN, bD, acc⟩, lastS, _, _, hlast, hdom => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨_, _, _, _, hwd_pos, _, _, _, _, _, _, hw_le, _, _, _, _⟩
    dsimp only [scanUnitExBlocks, flatCls]
    have hp1 := pushSurpEx_spec 1 1 Dn Dd 1 2 r.wn r.wd bN bD acc (by omega) hDd (by omega) (by omega) hwd_pos (by simpa using hlast.1) hdom
    set resSt := pushSurpEx 1 1 Dn Dd 1 2 r.wn r.wd (bN, bD, acc)
    refine ⟨?_, ?_, fun _ hc => by simp at hc, ?_⟩
    · intro e he; rw [List.mem_reverse]; exact pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he
    · intro e he; rw [List.mem_reverse] at he; have h := hp1.1.2.1 e he; exact ⟨h.1, h.2.1, h.2.2.1⟩
    · intro x hx1t hhalf
      have hwt := Table.WF.wt_huge (τ := tbl) t (mkRP r fn fd) hhalf
      have hcw : chargeOf t ((r.wn : ℝ) / r.wd) x.size = (r.wn : ℝ) / r.wd := by
        unfold chargeOf; rw [ite_eq_left hhalf, ite_eq_right (not_le.2 hx1t)]
      have hwx : wt tbl t (mkRP r fn fd) x = (r.wn : ℝ) / r.wd := by
        rw [hwt]; exact hcw
      have hx_cap : x.size ≤ ((1 : Nat) : ℝ) / (1 : Nat) := by
        simp only [Nat.cast_one, div_one]; exact x.le_one
      have hxgt : ((1 : Nat) : ℝ) / (2 : Nat) < x.size := by simpa using hhalf
      rcases hp1.2 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwx]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, List.mem_reverse.2 he, a, b, c1, d1, d2⟩
  | (minJ, cs) :: rest, accSt, lastS, hmem, hpw, hlast, hdom => by
    dsimp only [scanUnitExBlocks]
    rw [flatCls, List.flatMap_cons] at hmem hpw hlast ⊢
    dsimp only at hmem hpw hlast ⊢
    rw [List.map_append] at hpw
    have hb := scanUnitExCls_sound hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
      hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk
      cs (flatCls rest) accSt lastS (fun c hc => hmem c (List.mem_append_left _ hc)) (fun c hc => hmem c (List.mem_append_right _ hc))
      hpw (fun c hc => hprops_blk c (hmem c (List.mem_append_left _ hc))) hlast hdom
    set accSt' := scanUnitExCls r Dn Dd wLo wHi swLo swHi Dlo cs accSt
    obtain ⟨lastS', hlast', hdom'⟩ := hb.2.1
    have ih := scanUnitExBlocks_sound_aux hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
      hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_blk hprops_blk
      rest accSt' lastS' (fun c hc => hmem c (List.mem_append_right _ hc)) (List.pairwise_append.1 hpw).2.1 hlast' hdom'
    refine ⟨fun e he => ih.1 e (hb.1 e he), ih.2.1, fun c hc => ?_, ih.2.2.2⟩
    rw [List.mem_append] at hc
    rcases hc with hcs | hrest
    · intro x hxt hbx hx_half hcls
      rcases hb.2.2 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, c1, d1, d2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
    · exact ih.2.2.1 c hrest

theorem scanUnitExBlocks_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd Dn Dd wLo wHi swLo swHi Dlo : Nat} (hDd : 0 < Dd)
    (hwLo : wLo = (SV * r.wn) / r.wd) (hwHi : wHi = (SV * r.wn + r.wd - 1) / r.wd)
    (hswLo : swLo = SV - wLo) (hswHi : swHi = SV - wHi) (hDlo : Dlo = (SV * Dn) / Dd)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dn : ℝ) / Dd)
    (hk904 : r.k = 984 → ∃ c0 ∈ flatCls st.blocks, c0.j = 983 ∧ r.yn * c0.bjd ≤ c0.bjn * r.yd)
    {Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint st.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    let uEx := scanUnitExBlocks r Dn Dd wLo wHi swLo swHi Dlo st.blocks (0, 1, [])
    (∀ e ∈ uEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ x : Item, x.size < 1 - t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
      ∃ e ∈ uEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, _, _, _, _, _, _, _, hrk_range, _⟩
  rw [hwLo, hwHi] at hscan
  obtain ⟨hcv_all, hpw, _, hk_ex, _, hprops⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hlast0 : AfterLastS 0 (flatCls st.blocks) :=
    ⟨by norm_num, fun c _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have haux := scanUnitExBlocks_sound_aux hrows hinv r Dn Dd wLo wHi swLo swHi Dlo hDd hwLo hwHi hswLo hswHi hDlo
    hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hk904 hcv_all
    (fun c hc => ⟨(hprops c hc).2.1, (hprops c hc).2.2⟩) st.blocks (0, 1, []) 0
    (fun _ h => h) hpw hlast0 domEx_init
  have hspec := initSweepState_spec hrows
  have hmapj : (flatCls st.blocks).map (·.j) = (List.range' 2 982).reverse := by
    rw [← flatCls_j_map_eq hinv.1, hspec.1]
  refine ⟨haux.2.1, fun x hx1t => ?_⟩
  by_cases hxM : tbl.b tbl.M < x.size
  · by_cases hxhalf : 1 / 2 < x.size
    · exact haux.2.2.2 x hx1t hxhalf
    · have hcs := tbl_WF.cls_spec hxM (not_lt.1 hxhalf)
      have hjmem : tbl.cls x.size ∈ (flatCls st.blocks).map (·.j) := by
        rw [hmapj, List.mem_reverse, List.mem_range'_1]
        have hcM : tbl.cls x.size ≤ 983 := hcs.2.1
        exact ⟨hcs.1, by omega⟩
      obtain ⟨c, hc, hcj⟩ := List.mem_map.1 hjmem
      exact haux.2.2.1 c hc x hx1t hxM (not_lt.1 hxhalf) hcj.symm
  · have hnot_half : ¬ 1 / 2 < x.size := by
      have := tbl_WF.b_le_half tbl_WF.M_ge le_rfl; linarith
    unfold wt; rw [ite_eq_right hnot_half, ite_eq_right hxM]
    exact Or.inl (mul_le_mul_of_nonneg_right hD_tiny x.pos.le)

lemma scanGapExCls_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd : Nat) (hDd : 0 < Dd) (hrk903 : r.k ≤ 983)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c) :
    ∀ (cs tailCls : List ClassSt) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ cs, c ∈ flatCls st.blocks) →
    (∀ c ∈ tailCls, c ∈ flatCls st.blocks) →
    ((cs.map (·.j) ++ tailCls.map (·.j)).Pairwise (· > ·)) →
    (∀ c ∈ cs, c.j = r.k → checkThrClass r c = true) →
    AfterLastS lastS (cs ++ tailCls) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanGapExCls r Dn Dd cs accSt
    (∀ e ∈ accSt.2.2, e ∈ res.2.2) ∧
    (∃ lastS', AfterLastS lastS' tailCls ∧ DomEx lastS' res.1 res.2.1 res.2.2) ∧
    (∀ c ∈ cs, GapClassCoveredEx r t fn fd Dn Dd res.2.2 c.j)
  | [], tailCls, ⟨bN, bD, acc⟩, lastS, _, _, _, _, hlast, hdom => by
    exact ⟨fun _ h => h, ⟨lastS, hlast, hdom⟩, fun _ hc => by cases hc⟩
  | c :: cs, tailCls, ⟨bN, bD, acc⟩, lastS, hmem_cs, hmem_tail, hpw, hprops, hlast, hdom => by
    have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
    rcases hbf with ⟨hxpos, hypos, hud_pos, hvd_pos, hwd_pos, _, _, _, _, _, _, hw_le, _, _, _, hanc_facts⟩
    have hc_mem : c ∈ flatCls st.blocks := hmem_cs c (by simp)
    have hcv := hcv_blk c hc_mem
    have hcp := initClassValid_pos hrows hcv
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
    have hMwd_pos : 0 < c.M * r.wd := Nat.mul_pos hcv.2.2.2.2.2.1 hwd_pos
    dsimp only [scanGapExCls]
    by_cases hlt : c.j < r.k
    · have hblt : Nat.blt c.j r.k = true := Nat.ble_eq.mpr hlt
      rw [hblt]; dsimp only
      have hlast' : AfterLastS lastS (cs ++ tailCls) :=
        ⟨hlast.1, fun c' hc' => hlast.2 c' (by simp [hc'])⟩
      have ih := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
        cs tailCls (bN, bD, acc) lastS (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
        (fun c' hc' => hprops c' (by simp [hc'])) hlast' hdom
      refine ⟨ih.1, ih.2.1, fun c' hc' => ?_⟩
      rcases List.mem_cons.1 hc' with hc_eq | hc''
      · rw [hc_eq]
        intro x hxt hbx hx_half hcls
        exfalso
        have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
        obtain ⟨cK, hcK, hKeq, hKthr⟩ := hk_ex
        have hKcv := hcv_blk cK hcK
        have hKp := initClassValid_pos hrows hKcv
        unfold checkThrClass at hKthr
        simp only [Bool.and_eq_true, Nat.ble_eq] at hKthr
        have hu : (r.yn : ℝ) / r.yd ≤ tbl.ub r.k := by
          rw [← hKeq, ← hKp.2.2.2.2.2, div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast hKp.2.2.2.1)]
          exact_mod_cast hKthr.1.2
        have hle_b : tbl.ub r.k ≤ tbl.b c.j := by
          unfold Table.ub; exact tbl_WF.b_anti (by omega) (by change r.k - 1 ≤ 983; omega)
        linarith [hcs.2.2.1]
      · exact ih.2.2 c' hc''
    · have hblt : Nat.blt c.j r.k = false := by
        cases hb : Nat.blt c.j r.k
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hlt
      rw [hblt]; dsimp only
      have hlast1 := afterLastS_of_le_ub hrows hcv hb_le_ub (cs ++ tailCls)
        (fun c' hc' => hcv_blk c' (by rcases List.mem_append.1 hc' with hm | hm <;> [exact hmem_cs c' (by simp [hm]); exact hmem_tail c' hm]))
        hpw_cons
      by_cases hthr : c.j = r.k ∧ r.k ≤ 342
      · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = true := by
          simp [nat_beq_true hthr.1, Nat.ble_eq.mpr hthr.2]
        rw [hbl]; dsimp only
        have hct := hprops c (by simp) hthr.1
        have htc := chkThrClass_facts hrows r hcv hct ht_lo ht_hi hxpos hypos hud_pos hvd_pos hwd_pos hw_le
        have hK_thr : tbl.IsThr t c.j := ⟨hcv.1, by change c.j ≤ 342; omega, htc.1, htc.2.1⟩
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec r.yn r.yd Dn Dd c.bjn c.bjd r.un r.ud bN bD acc
          hypos hDd hcp.1 hcp.2.1 hud_pos hlast_c hdom
        set p1 := pushSurpEx r.yn r.yd Dn Dd c.bjn c.bjd r.un r.ud (bN, bD, acc)
        have ih := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
          cs tailCls p1 ((c.bjn : ℝ) / c.bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hxt hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hwl := tbl_WF.wt_large t (mkRP r fn fd) hcv.1 (by change c.j ≤ 342; omega) hcs.2.2.1 hcs.2.2.2
          rw [ite_eq_left hK_thr, ite_eq_left hxt] at hwl
          have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
          have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwl]; rfl) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''
      · have hbl : (Nat.beq c.j r.k && Nat.ble r.k 342) = false := by
          cases h1 : Nat.beq c.j r.k <;> cases h2 : Nat.ble r.k 342
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.ble_eq.mp h2⟩ hthr
        rw [hbl]; dsimp only
        obtain ⟨hdom1, hcov1⟩ := pushSurpEx_spec r.yn r.yd Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn)
          (c.M * r.wd) bN bD acc hypos hDd hcp.1 hcp.2.1 hMwd_pos hlast_c hdom
        set p1 := pushSurpEx r.yn r.yd Dn Dd c.bjn c.bjd (c.P * (r.wd - r.wn) + c.Q * r.wn) (c.M * r.wd) (bN, bD, acc)
        have ih := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
          cs tailCls p1 ((c.bjn : ℝ) / c.bjd) (fun c' hc' => hmem_cs c' (by simp [hc'])) hmem_tail hpw_tail
          (fun c' hc' => hprops c' (by simp [hc'])) hlast1 hdom1
        refine ⟨fun e he => ih.1 e (pushSurpEx_sub _ _ _ _ _ _ _ _ _ e he), ih.2.1, fun c' hc' => ?_⟩
        rcases List.mem_cons.1 hc' with hc_eq | hc''
        · rw [hc_eq]
          intro x hxt hbx hx_half hcls
          have hcs := tbl_WF.cls_spec hbx hx_half; rw [hcls] at hcs
          have hnot_thr : ¬ tbl.IsThr t c.j := by
            by_cases hjk : c.j = r.k
            · intro ht'; have : c.j ≤ 342 := ht'.2.1; exact absurd (by omega : r.k ≤ 342) (fun h => hthr ⟨hjk, h⟩)
            · exact not_isThr_of_ne_k hrows hcv_blk (fun _ => hk_ex) (fun h => by omega) (by omega) hxpos hypos ht_lo ht_hi hjk
          have hnot_anc : (mkRP r fn fd).anc ≠ some c.j := by
            intro ha; unfold mkRP at ha
            split_ifs at ha with hanc0
            have := hanc_facts hanc0; simp only [Option.some.injEq] at ha; omega
          have hwt := class_wt_other hrows hinv hd_lt ht_lt r fn fd hwd_pos hw_le hc_mem hnot_thr hnot_anc hcs.2.2.1 hcs.2.2.2
          have hwx : wt tbl t (mkRP r fn fd) x = ((c.P * (r.wd - r.wn) + c.Q * r.wn : Nat) : ℝ) / (c.M * r.wd) := by
            rw [hwt]
            push_cast [Nat.cast_sub hw_le]
            have : (r.wd : ℝ) ≠ 0 := by exact_mod_cast hwd_pos.ne'
            have : (c.M : ℝ) ≠ 0 := by exact_mod_cast hcv.2.2.2.2.2.1.ne'
            field_simp
          have hxgt : (c.bjn : ℝ) / c.bjd < x.size := by rw [hcp.2.2.2.2.1]; exact hcs.2.2.1
          have hx_cap : x.size ≤ (r.yn : ℝ) / r.yd := le_trans hxt ht_hi.le
          rcases hcov1 x.size (wt tbl t (mkRP r fn fd) x) hxgt hx_cap (by rw [hwx, Nat.cast_mul]) with h1 | ⟨e, he, a, b, c1, d1, d2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
        · exact ih.2.2 c' hc''

lemma scanGapExBlocks_sound_aux (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd : Nat} (Dn Dd : Nat) (hDd : 0 < Dd) (hrk903 : r.k ≤ 983)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hk_ex : ∃ c ∈ flatCls st.blocks, c.j = r.k ∧ checkThrClass r c = true)
    (hcv_blk : ∀ c ∈ flatCls st.blocks, initClassValid c)
    (hprops_blk : ∀ c ∈ flatCls st.blocks, c.j = r.k → checkThrClass r c = true) :
    ∀ (blocks : List (Nat × List ClassSt)) (accSt : Nat × Nat × List (Nat × Nat × Nat × Nat)) (lastS : ℝ),
    (∀ c ∈ flatCls blocks, c ∈ flatCls st.blocks) →
    ((flatCls blocks).map (·.j)).Pairwise (· > ·) →
    AfterLastS lastS (flatCls blocks) →
    DomEx lastS accSt.1 accSt.2.1 accSt.2.2 →
    let res := scanGapExBlocks r Dn Dd blocks accSt
    (∀ e ∈ accSt.2.2, e ∈ res) ∧
    (∀ e ∈ res, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ c ∈ flatCls blocks, GapClassCoveredEx r t fn fd Dn Dd res c.j)
  | [], ⟨bN, bD, acc⟩, _, _, _, _, hdom => by
    refine ⟨fun _ h => by simpa [scanGapExBlocks] using h,
            fun e he => by rw [scanGapExBlocks, List.mem_reverse] at he; have h := hdom.2.1 e he; exact ⟨h.1, h.2.1, h.2.2.1⟩,
            fun _ hc => by simp [flatCls] at hc⟩
  | (minJ, cs) :: rest, accSt, lastS, hmem, hpw, hlast, hdom => by
    dsimp only [scanGapExBlocks]
    rw [flatCls, List.flatMap_cons] at hmem hpw hlast ⊢
    dsimp only at hmem hpw hlast ⊢
    rw [List.map_append] at hpw
    have hb := scanGapExCls_sound hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk
      cs (flatCls rest) accSt lastS (fun c hc => hmem c (List.mem_append_left _ hc)) (fun c hc => hmem c (List.mem_append_right _ hc))
      hpw (fun c hc => hprops_blk c (hmem c (List.mem_append_left _ hc))) hlast hdom
    set accSt' := scanGapExCls r Dn Dd cs accSt
    obtain ⟨lastS', hlast', hdom'⟩ := hb.2.1
    have ih := scanGapExBlocks_sound_aux hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt hk_ex hcv_blk hprops_blk
      rest accSt' lastS' (fun c hc => hmem c (List.mem_append_right _ hc)) (List.pairwise_append.1 hpw).2.1 hlast' hdom'
    refine ⟨fun e he => ih.1 e (hb.1 e he), ih.2.1, fun c hc => ?_⟩
    rw [List.mem_append] at hc
    rcases hc with hcs | hrest
    · intro x hxt hbx hx_half hcls
      rcases hb.2.2 c hcs x hxt hbx hx_half hcls with h1 | ⟨e, he, a, b, c1, d1, d2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e, ih.1 e he, a, b, c1, d1, d2⟩
    · exact ih.2.2 c hrest

theorem scanGapExBlocks_sound (hrows : checkAllRowsOK = true)
    {st : SweepState} {done todo : List EvItem} (hinv : SweepInv st done todo)
    (r : DualRow) {prevYn prevYd fn fd Dn Dd : Nat} (hDd : 0 < Dd) (hrk903 : r.k ≤ 983)
    (hbasic : checkBasicRow r prevYn prevYd fn fd todo = true)
    {t : ℝ} (ht_lo : (r.xn : ℝ) / r.xd < t) (ht_hi : t < (r.yn : ℝ) / r.yd)
    (hd_lt : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t)
    (ht_lt : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (hD_tiny : (fn : ℝ) / fd * tbl.tinyD t ((r.wn : ℝ) / r.wd) ≤ (Dn : ℝ) / Dd)
    {wLo wHi Dint : Nat} {uEnts gEnts : List (Nat × Nat × Nat)}
    (hscan : scanBlocksInt r wLo wHi Dint st.blocks 0 [] 0 [] (Nat.beq r.k 984) (Nat.beq r.anc 0) =
      (true, true, uEnts, gEnts)) :
    let gEx := scanGapExBlocks r Dn Dd st.blocks (0, 1, [])
    (∀ e ∈ gEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2) ∧
    (∀ x : Item, x.size ≤ t →
      wt tbl t (mkRP r fn fd) x ≤ ((Dn : ℝ) / Dd) * x.size ∨
      ∃ e ∈ gEx, 0 < e.1 ∧ 0 < e.2.1 ∧ 0 < e.2.2.2 ∧ (e.1 : ℝ) / e.2.1 < x.size ∧
        wt tbl t (mkRP r fn fd) x - ((Dn : ℝ) / Dd) * x.size ≤ (e.2.2.1 : ℝ) / e.2.2.2) := by
  have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo hbasic
  rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, _, h2y, _, _, _, _, _, hrk_range, _⟩
  obtain ⟨hcv_all, hpw, _, hk_ex, _, hprops⟩ :=
    scan_classes_all_props hrows hinv.1 hxpos hypos hxy_nat hrk_range hscan
  have hlast0 : AfterLastS 0 (flatCls st.blocks) :=
    ⟨by norm_num, fun c _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  have haux := scanGapExBlocks_sound_aux hrows hinv r Dn Dd hDd hrk903 hbasic ht_lo ht_hi hd_lt ht_lt
    (hk_ex hrk903) hcv_all (fun c hc => (hprops c hc).2.1) st.blocks (0, 1, []) 0
    (fun _ h => h) hpw hlast0 domEx_init
  have hspec := initSweepState_spec hrows
  have hmapj : (flatCls st.blocks).map (·.j) = (List.range' 2 982).reverse := by
    rw [← flatCls_j_map_eq hinv.1, hspec.1]
  refine ⟨haux.2.1, fun x hxt => ?_⟩
  by_cases hxM : tbl.b tbl.M < x.size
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
    exact haux.2.2 c hc x hxt hxM hhalf hcj.symm
  · have hnot_half : ¬ 1 / 2 < x.size := by
      have := tbl_WF.b_le_half tbl_WF.M_ge le_rfl; linarith
    unfold wt; rw [ite_eq_right hnot_half, ite_eq_right hxM]
    exact Or.inl (mul_le_mul_of_nonneg_right hD_tiny x.pos.le)

end C94.Cert
