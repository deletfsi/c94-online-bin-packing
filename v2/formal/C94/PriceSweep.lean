-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceTable

@[expose] public section
namespace C94.Cert
set_option maxRecDepth 200000
set_option Elab.async false
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

lemma sum_bool_split_PQ {α : Type*} (p : α → Bool) (f : α → Nat) : ∀ l : List α,
    (l.map (fun e => if Bool.beq (!p e) true then f e else 0)).sum +
    (l.map (fun e => if Bool.beq (!p e) false then f e else 0)).sum = (l.map f).sum
  | [] => rfl
  | e :: l => by
    simp only [List.map_cons, List.sum_cons]
    have ih := sum_bool_split_PQ p f l
    cases hp : p e
    · simp only [hp, Bool.not_false] at *; change (f e + _) + (0 + _) = f e + _; omega
    · simp only [hp, Bool.not_true] at *; change (0 + _) + (f e + _) = f e + _; omega

lemma sum_bool_true_eq {α : Type*} (p : α → Bool) (f : α → Nat) : ∀ l : List α,
    (l.map (fun e => if p e then 0 else f e)).sum =
    (l.map (fun e => if Bool.beq (!p e) true then f e else 0)).sum
  | [] => rfl
  | e :: l => by
    simp only [List.map_cons, List.sum_cons, sum_bool_true_eq p f l]
    cases p e <;> simp [Bool.beq]

theorem initSweepState_spec (hrows : checkAllRowsOK = true) :
    ((flatCls initSweepState.blocks).map (·.j)) = (List.range' 2 982).reverse ∧
    BlocksSplitInv initSweepState.blocks ∧
    (∀ c ∈ flatCls initSweepState.blocks, initClassValid c ∧
      c.P = evSum c.j true (canonEvs.map (·.1)) ∧
      c.Q = evSum c.j true (canonEvs.map (·.1)) + evSum c.j false (canonEvs.map (·.1))) ∧
    initTinyValid initSweepState.tiny ∧
    initSweepState.tiny.P = evSum 984 true (canonEvs.map (·.1)) ∧
    initSweepState.tiny.Q = evSum 984 true (canonEvs.map (·.1)) + evSum 984 false (canonEvs.map (·.1)) := by
  have hinfo := checkAllRowsOK_spec hrows
  have h := hrows
  unfold checkAllRowsOK at h
  simp only [Bool.and_eq_true] at h
  have haux := h.2
  rcases hbL : bL with _ | ⟨b0, _ | ⟨b1, bRest⟩⟩
  · have := hinfo.bLen; rw [hbL] at this; simp at this
  · have := hinfo.bLen; rw [hbL] at this; simp at this
  · rw [hbL] at haux
    dsimp only at haux
    have hlenRest : 2 + bRest.length = 984 := by
      have := hinfo.bLen; rw [hbL] at this; simp at this; omega
    have hnd : (propL.map (·.1)).Nodup := by rw [hinfo.propKeys]; exact List.nodup_range'
    have hrowFind : ∀ j D items, (j, D, items) ∈ propL → classRow j = (D, items) := by
      intro j D items hm
      unfold classRow
      rw [find_eq_of_mem_nodup (·.1) propL (j, D, items) hm hnd]
      simp
    have hspec := initSweepAux_spec bRest b1 2 propL [] haux le_rfl hlenRest
      (by simp [hbL])
      (fun r hr => by rw [hbL, show 2 + r = r + 1 + 1 by omega]; simp [List.getD_eq_getElem?_getD])
      hrowFind (by simp) (fun _ h => by simp at h)
    have hinit : initSweepState = initSweepAux b1 [] propL bRest := by
      unfold initSweepState; rw [hbL]
    rw [hinit]
    have hperm_j : ∀ j, 2 ≤ j → j ≤ 984 → ∀ isSub,
        evSum j isSub (canonEvs.map (·.1)) =
        ((classRow j).2.map (fun e =>
          let vol := rowVol j (bL.getD (j - 1) (0, 1)) e
          if Bool.beq (!Nat.blt vol.2 (2 * vol.1)) isSub then e.2.2.2 else 0)).sum := by
      intro j hj2 hj904 isSub
      rw [evSum_eq_filter j isSub (canonEvs.map (·.1)),
          evSum_perm j isSub (canonEvs_class_perm hinfo hrows j hj2 hj904),
          items_evSum j (bL.getD (j - 1) (0, 1)) isSub (classRow j).2]
    refine ⟨hspec.1, hspec.2.1, fun c hc => ?_, hspec.2.2.2.1, ?_, ?_⟩
    · obtain ⟨hcv, hcP, hcQ⟩ := hspec.2.2.1 c hc
      have hjge : 2 ≤ c.j := hcv.1
      have hjle : c.j ≤ 983 := hcv.2.1
      have hjne : Nat.beq c.j 984 = false := nat_beq_false (by omega)
      have hrw : ∀ isSub,
          ((classRow c.j).2.map (fun e =>
            let vol := rowVol c.j (bL.getD (c.j - 1) (0, 1)) e
            if Bool.beq (!Nat.blt vol.2 (2 * vol.1)) isSub then e.2.2.2 else 0)).sum =
          ((classRow c.j).2.map (fun e =>
            let bp := bL.getD (c.j - 1) (0, 1)
            if Bool.beq (!Nat.blt bp.2 (2 * (e.1 * bp.1))) isSub then e.2.2.2 else 0)).sum := by
        intro isSub; simp [rowVol, hjne]
      refine ⟨hcv, ?_, ?_⟩
      · rw [hperm_j c.j hjge (by omega) true, hrw true, hcP]
        exact sum_bool_true_eq (fun (e : Nat × Nat × Nat × Nat) =>
          let bp := bL.getD (c.j - 1) (0, 1); Nat.blt bp.2 (2 * (e.1 * bp.1))) (fun e => e.2.2.2) _
      · rw [hperm_j c.j hjge (by omega) true, hperm_j c.j hjge (by omega) false, hrw true, hrw false, hcQ]
        exact (sum_bool_split_PQ (fun (e : Nat × Nat × Nat × Nat) =>
          let bp := bL.getD (c.j - 1) (0, 1); Nat.blt bp.2 (2 * (e.1 * bp.1))) (fun e => e.2.2.2) _).symm
    · rw [hperm_j 984 (by omega) le_rfl true, hspec.2.2.2.2.1]
      simp only [rowVol, nat_beq_true rfl, ↓reduceIte]
      exact sum_bool_true_eq (fun (e : Nat × Nat × Nat × Nat) =>
        let vr := resL.getD (e.1 - 1) (0, 1); Nat.blt vr.2 (2 * vr.1)) (fun e => e.2.2.2) _
    · rw [hperm_j 984 (by omega) le_rfl true, hperm_j 984 (by omega) le_rfl false, hspec.2.2.2.2.2]
      simp only [rowVol, nat_beq_true rfl, ↓reduceIte]
      exact (sum_bool_split_PQ (fun (e : Nat × Nat × Nat × Nat) =>
        let vr := resL.getD (e.1 - 1) (0, 1); Nat.blt vr.2 (2 * vr.1)) (fun e => e.2.2.2) _).symm

lemma canonEvs_evBounds (hrows : checkAllRowsOK = true) :
    ∀ ev ∈ canonEvs.map (·.1), 0 < ev.bpd ∧ ev.bpn ≤ ev.bpd := by
  have hinfo := checkAllRowsOK_spec hrows
  intro ev hev
  rw [(canonEvs_perm hinfo hrows).mem_iff] at hev
  simp only [List.mem_flatMap, List.mem_map] at hev
  obtain ⟨⟨j, D, items⟩, hjmem, e, he, rfl⟩ := hev
  have hjIn : j ∈ propL.map (·.1) := List.mem_map_of_mem hjmem
  rw [hinfo.propKeys, List.mem_range'_1] at hjIn
  have hnd : (propL.map (·.1)).Nodup := by rw [hinfo.propKeys]; exact List.nodup_range'
  have hcr : classRow j = (D, items) := by
    unfold classRow; rw [find_eq_of_mem_nodup (·.1) propL (j, D, items) hjmem hnd]; simp
  by_cases hj904 : j = 984
  · subst hj904
    rw [← hcr] at he
    obtain ⟨h1, hle⟩ := hinfo.tinyRes e he
    have hlt : e.1 - 1 < resL.length := by omega
    have hvr := hinfo.resPos (resL.getD (e.1 - 1) (0, 1)) (getD_mem hlt)
    have hvol : rowVol 984 (bL.getD 983 (0, 1)) e = resL.getD (e.1 - 1) (0, 1) := by
      simp [rowVol]
    have hb := mkVolEv_bp 984 (resL.getD (e.1 - 1) (0, 1)) e.2.2.2
    show 0 < (mkVolEv 984 (rowVol 984 (bL.getD (984 - 1) (0, 1)) e) e.2.2.2).bpd ∧
      (mkVolEv 984 (rowVol 984 (bL.getD (984 - 1) (0, 1)) e) e.2.2.2).bpn ≤
        (mkVolEv 984 (rowVol 984 (bL.getD (984 - 1) (0, 1)) e) e.2.2.2).bpd
    rw [show (984 - 1 : Nat) = 983 by rfl, hvol, hb.1, hb.2]
    refine ⟨hvr.1, ?_⟩
    split_ifs <;> omega
  · have hj903 : j ≤ 983 := by omega
    rw [← hcr] at he
    have hsm := hinfo.smallPos j hjIn.1 hj903 e he
    have hbp := hinfo.bPos (bL.getD (j - 1) (0, 1)) (getD_mem (by rw [hinfo.bLen]; omega))
    have hvol : rowVol j (bL.getD (j - 1) (0, 1)) e = (e.1 * (bL.getD (j - 1) (0, 1)).1, (bL.getD (j - 1) (0, 1)).2) := by
      simp [rowVol, nat_beq_false hj904]
    have hb := mkVolEv_bp j (e.1 * (bL.getD (j - 1) (0, 1)).1, (bL.getD (j - 1) (0, 1)).2) e.2.2.2
    show 0 < (mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2).bpd ∧
      (mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2).bpn ≤
        (mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2).bpd
    rw [hvol, hb.1, hb.2]
    refine ⟨hbp.1, ?_⟩
    split_ifs <;> omega

lemma evList_perm : evList.Perm (canonEvs.map (·.1)) := by
  unfold evList
  exact (fastSort_perm evKeyLe 14 canonEvs).map (·.1)

lemma checkEventsOK_spec (h : checkEventsOK = true) :
    (∀ e ∈ evList, 0 < e.bpd ∧ e.bpn ≤ e.bpd) ∧ bpsNondecr evList = true := by
  unfold checkEventsOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt, Nat.ble_eq] at h
  refine ⟨fun e he => ?_, h.2⟩
  have h1 := h.1 e he
  omega

theorem initSweepState_SweepInv (hrows : checkAllRowsOK = true) (hevs : checkEventsOK = true) :
    SweepInv initSweepState [] evList := by
  obtain ⟨_, _, _, _, _, _⟩ := initSweepState_spec hrows
  obtain ⟨heBounds, hndec⟩ := checkEventsOK_spec hevs
  refine ⟨sameSkeleton_refl _, sameClsMeta_refl _, by simpa using evList_perm, hndec, ?_, ?_, ?_, ?_⟩
  · simpa using heBounds
  · intro c hc
    obtain ⟨_, hcP, hcQ⟩ := (initSweepState_spec hrows).2.2.1 c hc
    simp [evSum, hcP, hcQ]
  · simp [evSum, (initSweepState_spec hrows).2.2.2.2.1]
  · simp [evSum, (initSweepState_spec hrows).2.2.2.2.2]

def updateClsPQ (isSub : Bool) (s : Nat) (c : ClassSt) : ClassSt :=
  match isSub with | true => { c with Q := c.Q - s } | false => { c with P := c.P + s }

lemma updateClsPQ_meta (isSub : Bool) (s : Nat) (c : ClassSt) :
    sameClsMeta c (updateClsPQ isSub s c) := by
  cases isSub <;> simp [updateClsPQ, sameClsMeta]

-- lemma forall₂_append_self is defined earlier; keep only one copy!

lemma forall₂_sameClsMeta_refl : ∀ l : List ClassSt, List.Forall₂ sameClsMeta l l
  | [] => List.Forall₂.nil
  | x :: xs => List.Forall₂.cons (sameClsMeta_refl x) (forall₂_sameClsMeta_refl xs)

lemma applyEvClsAux_spec (j : Nat) (isSub : Bool) (s : Nat) :
    ∀ (acc cs out : List ClassSt),
    (∀ c ∈ acc, c.j ≠ j) →
    (cs.map (·.j)).Nodup →
    applyEvClsAux j isSub s acc cs = some out →
    List.Forall₂ sameClsMeta (acc.reverse ++ cs) out ∧
    (∃ c ∈ cs, c.j = j) ∧
    (∀ c' ∈ out, (c'.j ≠ j ∧ c' ∈ acc.reverse ++ cs) ∨
      (c'.j = j ∧ ∃ c ∈ cs, c.j = j ∧
        (isSub = true → s ≤ c.Q) ∧ c' = updateClsPQ isSub s c))
  | _, [], _, _, _, h => by simp [applyEvClsAux] at h
  | acc, c :: rest, out, hacc, hnd, h => by
    unfold applyEvClsAux at h
    cases hbj : Nat.beq c.j j
    · rw [hbj] at h; dsimp only at h
      have hne : c.j ≠ j := fun heq => by rw [nat_beq_true heq] at hbj; cases hbj
      have hacc' : ∀ x ∈ c :: acc, x.j ≠ j := by
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · exact hne
        · exact hacc x hx'
      have hnd' := (List.nodup_cons.1 hnd).2
      obtain ⟨hf, ⟨c0, hc0, hc0j⟩, hout⟩ := applyEvClsAux_spec j isSub s (c :: acc) rest out hacc' hnd' h
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hf hout
      refine ⟨hf, ⟨c0, by simp [hc0], hc0j⟩, fun c' hc' => ?_⟩
      rcases hout c' hc' with ⟨hj', hmem'⟩ | ⟨hj', a, ha, haj, hupd⟩
      · exact Or.inl ⟨hj', hmem'⟩
      · exact Or.inr ⟨hj', a, by simp [ha], haj, hupd⟩
    · rw [hbj] at h; dsimp only at h
      have hcj : c.j = j := Nat.eq_of_beq_eq_true hbj
      have hsub_eq : ∀ res, some res = some out → res = out := fun _ h => Option.some.inj h
      cases isSub
      · simp only at h
        obtain rfl := hsub_eq _ h
        refine ⟨?_, ⟨c, by simp, hcj⟩, ?_⟩
        · change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
            (acc.reverseAux (updateClsPQ false s c :: rest))
          rw [List.reverseAux_eq_append]
          change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
            (acc.reverse ++ updateClsPQ false s c :: rest)
          exact forall₂_append_self (forall₂_sameClsMeta_refl acc.reverse)
            (List.Forall₂.cons (updateClsPQ_meta false s c) (forall₂_sameClsMeta_refl rest))
        · intro c' hc'
          change c' ∈ acc.reverseAux (updateClsPQ false s c :: rest) at hc'
          rw [List.reverseAux_eq_append] at hc'
          change c' ∈ acc.reverse ++ updateClsPQ false s c :: rest at hc'
          rcases List.mem_append.1 hc' with hp | hc_rest
          · exact Or.inl ⟨fun h => hacc c' (List.mem_reverse.1 hp) h, List.mem_append.2 (Or.inl hp)⟩
          · rcases List.mem_cons.1 hc_rest with rfl | hr
            · refine Or.inr ⟨hcj, c, by simp, hcj, (fun h => by cases h), rfl⟩
            · have hne : c'.j ≠ j := by
                intro heq
                have hm : c'.j ∈ rest.map (·.j) := List.mem_map_of_mem hr
                rw [heq, ← hcj] at hm
                exact (List.nodup_cons.1 hnd).1 hm
              exact Or.inl ⟨hne, by simp [hr]⟩
      · simp only at h
        cases hs : Nat.ble s c.Q
        · rw [hs] at h; cases h
        · rw [hs] at h; dsimp only at h
          obtain rfl := hsub_eq _ h
          have hsQ : s ≤ c.Q := Nat.ble_eq.mp hs
          refine ⟨?_, ⟨c, by simp, hcj⟩, ?_⟩
          · change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
              (acc.reverseAux (updateClsPQ true s c :: rest))
            rw [List.reverseAux_eq_append]
            change List.Forall₂ sameClsMeta (acc.reverse ++ c :: rest)
              (acc.reverse ++ updateClsPQ true s c :: rest)
            exact forall₂_append_self (forall₂_sameClsMeta_refl acc.reverse)
              (List.Forall₂.cons (updateClsPQ_meta true s c) (forall₂_sameClsMeta_refl rest))
          · intro c' hc'
            change c' ∈ acc.reverseAux (updateClsPQ true s c :: rest) at hc'
            rw [List.reverseAux_eq_append] at hc'
            change c' ∈ acc.reverse ++ updateClsPQ true s c :: rest at hc'
            rcases List.mem_append.1 hc' with hp | hc_rest
            · exact Or.inl ⟨fun h => hacc c' (List.mem_reverse.1 hp) h, List.mem_append.2 (Or.inl hp)⟩
            · rcases List.mem_cons.1 hc_rest with rfl | hr
              · refine Or.inr ⟨hcj, c, by simp, hcj, (fun _ => hsQ), rfl⟩
              · have hne : c'.j ≠ j := by
                  intro heq
                  have hm : c'.j ∈ rest.map (·.j) := List.mem_map_of_mem hr
                  rw [heq, ← hcj] at hm
                  exact (List.nodup_cons.1 hnd).1 hm
                exact Or.inl ⟨hne, by simp [hr]⟩

lemma applyEvBlocksAux_spec (j : Nat) (isSub : Bool) (s : Nat) :
    ∀ (acc blocks out : List (Nat × List ClassSt)),
    BlocksSplitInv (acc.reverse ++ blocks) →
    ((flatCls blocks).map (·.j)).Nodup →
    (∀ c ∈ flatCls acc, c.j ≠ j) →
    applyEvBlocksAux j isSub s acc blocks = some out →
    sameSkeleton (acc.reverse ++ blocks) out ∧
    (∀ c' ∈ flatCls out, (c'.j ≠ j ∧ c' ∈ flatCls (acc.reverse ++ blocks)) ∨
      (c'.j = j ∧ ∃ c ∈ flatCls blocks, c.j = j ∧
        (isSub = true → s ≤ c.Q) ∧ c' = updateClsPQ isSub s c))
  | _, [], _, _, _, _, h => by simp [applyEvBlocksAux] at h
  | acc, (minJ, cs) :: rest, out, hsplit, hnd, hacc, h => by
    unfold applyEvBlocksAux at h
    cases hblt : Nat.blt j minJ
    · rw [hblt] at h; dsimp only at h
      have hge : minJ ≤ j := by
        have hnot : ¬ (j + 1 ≤ minJ) := fun hl => by
          have : Nat.blt j minJ = true := Nat.ble_eq.mpr hl
          rw [hblt] at this; cases this
        omega
      have hblk_split := hsplit acc.reverse minJ cs rest rfl
      have hrest_ne : ∀ p ∈ rest, ∀ c ∈ p.2, c.j ≠ j := by
        intro p hp c hc heq
        have := hblk_split.2.2 p hp c hc
        omega
      cases hcs : applyEvClsAux j isSub s [] cs with
      | none => rw [hcs] at h; cases h
      | some cs' =>
        rw [hcs] at h; dsimp only at h
        obtain rfl := Option.some.inj h
        have hnd_cs : (cs.map (·.j)).Nodup := by
          simp only [flatCls, List.flatMap_cons, List.map_append, List.nodup_append] at hnd
          exact hnd.1
        obtain ⟨hf, _, hcs_out⟩ := applyEvClsAux_spec j isSub s [] cs cs' (fun _ hc => by simp at hc) hnd_cs hcs
        simp only [List.reverse_nil, List.nil_append] at hf hcs_out
        have hrev_app : acc.reverseAux ((minJ, cs') :: rest) = acc.reverse ++ (minJ, cs') :: rest := by
          rw [List.reverseAux_eq_append]
          rfl
        refine ⟨?_, ?_⟩
        · rw [hrev_app]
          exact forall₂_append_self (sameSkeleton_refl acc.reverse)
            (List.Forall₂.cons ⟨rfl, hf⟩ (sameSkeleton_refl rest))
        · intro c' hc'
          rw [hrev_app] at hc'
          simp only [flatCls, List.flatMap_append, List.flatMap_cons, List.mem_append] at hc' ⊢
          rcases hc' with hp | hmid | hr
          · refine Or.inl ⟨fun heq => hacc c' (by
              simp only [flatCls, List.mem_flatMap] at hp ⊢
              obtain ⟨p, hpm, hcm⟩ := hp
              exact ⟨p, List.mem_reverse.1 hpm, hcm⟩) heq, ?_⟩
            left; exact hp
          · rcases hcs_out c' hmid with ⟨hne, hmem⟩ | ⟨heq, c0, hc0, hc0j, hupd⟩
            · exact Or.inl ⟨hne, Or.inr (Or.inl hmem)⟩
            · exact Or.inr ⟨heq, c0, by simp [hc0], hc0j, hupd⟩
          · have hmem_rest : c' ∈ flatCls rest := hr
            obtain ⟨p, hpm, hcm⟩ := List.mem_flatMap.1 hmem_rest
            exact Or.inl ⟨hrest_ne p hpm c' hcm, Or.inr (Or.inr hr)⟩
    · rw [hblt] at h; dsimp only at h
      have hjlt : j < minJ := Nat.ble_eq.mp hblt
      have hblk_split := hsplit acc.reverse minJ cs rest rfl
      have hcs_ne : ∀ c ∈ cs, c.j ≠ j := by
        intro c hc heq
        have := hblk_split.2.1 c hc
        omega
      have hacc' : ∀ c ∈ flatCls ((minJ, cs) :: acc), c.j ≠ j := by
        intro c hc
        simp only [flatCls, List.flatMap_cons, List.mem_append] at hc
        rcases hc with h1 | h2
        · exact hcs_ne c h1
        · exact hacc c h2
      have hnd' : ((flatCls rest).map (·.j)).Nodup := by
        simp only [flatCls, List.flatMap_cons, List.map_append, List.nodup_append] at hnd
        exact hnd.2.1
      have hsplit' : BlocksSplitInv (((minJ, cs) :: acc).reverse ++ rest) := by
        simpa [List.reverse_cons, List.append_assoc] using hsplit
      obtain ⟨hf, hout⟩ := applyEvBlocksAux_spec j isSub s ((minJ, cs) :: acc) rest out hsplit' hnd' hacc' h
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at hf hout
      refine ⟨hf, fun c' hc' => ?_⟩
      rcases hout c' hc' with ⟨hne, hmem⟩ | ⟨heq, c0, hc0, hc0j, hupd⟩
      · exact Or.inl ⟨hne, hmem⟩
      · exact Or.inr ⟨heq, c0, by simp only [flatCls, List.flatMap_cons, List.mem_append]; right; exact hc0, hc0j, hupd⟩

lemma evSum_append_singleton (j : Nat) (isSub : Bool) (done : List EvItem) (ev : EvItem) :
    evSum j isSub (done ++ [ev]) =
      evSum j isSub done + if j = ev.j ∧ isSub = ev.isSub then ev.s else 0 := by
  rw [evSum_append]
  simp only [evSum, Nat.add_zero]
  by_cases hj : ev.j = j
  · subst hj
    simp only [nat_beq_true rfl, Bool.true_and, true_and]
    cases ev.isSub <;> cases isSub <;> simp [Bool.beq]
  · have hnf : Nat.beq ev.j j = false := nat_beq_false hj
    simp [hnf, Ne.symm hj]

theorem applyEv_SweepInv (hrows : checkAllRowsOK = true) {st st' : SweepState} {done : List EvItem}
    {ev : EvItem} {todo : List EvItem}
    (hinv : SweepInv st done (ev :: todo)) (happ : applyEv st ev = some st') :
    SweepInv st' (done ++ [ev]) todo := by
  obtain ⟨hskel, htinymeta, hperm, hndec, hbounds, hblkpq, htinyp, htinyq⟩ := hinv
  have hspec := initSweepState_spec hrows
  have hnodup : ((flatCls st.blocks).map (·.j)).Nodup := by
    rw [← flatCls_j_map_eq hskel, hspec.1, List.nodup_reverse]
    exact List.nodup_range'
  have hsplit := sameSkeleton_blocksSplitInv hskel hspec.2.1
  have hndec' : bpsNondecr todo = true := by
    cases todo with
    | nil => rfl
    | cons _ _ => simp only [bpsNondecr, Bool.and_eq_true] at hndec; exact hndec.2
  have hperm' : ((done ++ [ev]) ++ todo).Perm (canonEvs.map (·.1)) := by
    simpa [List.append_assoc] using hperm
  have hbounds' : ∀ e ∈ (done ++ [ev]) ++ todo, 0 < e.bpd ∧ e.bpn ≤ e.bpd := by
    simpa [List.append_assoc] using hbounds
  unfold applyEv at happ
  cases hev904 : Nat.beq ev.j 984
  · rw [hev904] at happ; dsimp only at happ
    have hne904 : ev.j ≠ 984 := fun h => by rw [nat_beq_true h] at hev904; cases hev904
    cases hb : applyEvBlocksAux ev.j ev.isSub ev.s [] st.blocks with
    | none => rw [hb] at happ; cases happ
    | some blocks' =>
      rw [hb] at happ; dsimp only at happ
      obtain rfl := Option.some.inj happ
      obtain ⟨hsk', hout⟩ := applyEvBlocksAux_spec ev.j ev.isSub ev.s [] st.blocks blocks'
        hsplit hnodup (fun _ h => by simp [flatCls] at h) hb
      simp only [List.reverse_nil, List.nil_append] at hsk' hout
      refine ⟨sameSkeleton_trans hskel hsk', htinymeta, hperm', hndec', hbounds', ?_, ?_, ?_⟩
      · intro c' hc'
        rcases hout c' hc' with ⟨hne, hmem⟩ | ⟨heq, c, hc, hcj, hq_le, rfl⟩
        · obtain ⟨hcP, hcQ⟩ := hblkpq c' hmem
          have h1 := evSum_append_singleton c'.j false done ev
          have h2 := evSum_append_singleton c'.j true done ev
          rw [ite_eq_right (by omega), Nat.add_zero] at h1 h2
          rw [h1, h2]; exact ⟨hcP, hcQ⟩
        · obtain ⟨hcP, hcQ⟩ := hblkpq c hc
          have hj_eq : (updateClsPQ ev.isSub ev.s c).j = ev.j := by
            rw [← (updateClsPQ_meta ev.isSub ev.s c).1, hcj]
          rw [hj_eq]
          cases hsub : ev.isSub
          · have h1 := evSum_append_singleton ev.j false done ev
            have h2 := evSum_append_singleton ev.j true done ev
            rw [ite_eq_left ⟨rfl, hsub.symm⟩] at h1
            rw [ite_eq_right (by simp [hsub]), Nat.add_zero] at h2
            dsimp only [updateClsPQ]
            rw [h1, h2, ← hcj]; exact ⟨by omega, hcQ⟩
          · have h1 := evSum_append_singleton ev.j false done ev
            have h2 := evSum_append_singleton ev.j true done ev
            rw [ite_eq_right (by simp [hsub]), Nat.add_zero] at h1
            rw [ite_eq_left ⟨rfl, hsub.symm⟩] at h2
            have hle : ev.s ≤ c.Q := hq_le hsub
            dsimp only [updateClsPQ]
            rw [h1, h2, ← hcj]; exact ⟨hcP, by omega⟩
      · have h1 := evSum_append_singleton 984 false done ev
        rw [ite_eq_right (by omega), Nat.add_zero] at h1
        simpa [h1] using htinyp
      · have h2 := evSum_append_singleton 984 true done ev
        rw [ite_eq_right (by omega), Nat.add_zero] at h2
        simpa [h2] using htinyq
  · rw [hev904] at happ; dsimp only at happ
    have hj904 : ev.j = 984 := Nat.eq_of_beq_eq_true hev904
    have hnot904 : ∀ c ∈ flatCls st.blocks, c.j ≠ 984 := by
      intro c hc heq
      have hm : c.j ∈ (flatCls st.blocks).map (·.j) := List.mem_map_of_mem hc
      rw [← flatCls_j_map_eq hskel, hspec.1, List.mem_reverse, List.mem_range'_1] at hm
      omega
    cases hsub : ev.isSub
    · rw [hsub] at happ; dsimp only at happ
      obtain rfl := Option.some.inj happ
      refine ⟨hskel, sameClsMeta_trans htinymeta (updateClsPQ_meta false ev.s st.tiny),
        hperm', hndec', hbounds', ?_, ?_, ?_⟩
      · intro c hc
        have hne := hnot904 c hc
        have h1 := evSum_append_singleton c.j false done ev
        have h2 := evSum_append_singleton c.j true done ev
        rw [ite_eq_right (by omega), Nat.add_zero] at h1 h2
        rw [h1, h2]; exact hblkpq c hc
      · have h1 := evSum_append_singleton 984 false done ev
        rw [ite_eq_left ⟨hj904.symm, hsub.symm⟩] at h1
        dsimp only; rw [h1]; omega
      · have h2 := evSum_append_singleton 984 true done ev
        rw [ite_eq_right (by simp [hsub])] at h2
        dsimp only; rw [h2]; omega
    · rw [hsub] at happ; dsimp only at happ
      cases hle : Nat.ble ev.s st.tiny.Q
      · rw [hle] at happ; cases happ
      · rw [hle] at happ; dsimp only at happ
        obtain rfl := Option.some.inj happ
        have hsQ : ev.s ≤ st.tiny.Q := Nat.ble_eq.mp hle
        refine ⟨hskel, sameClsMeta_trans htinymeta (updateClsPQ_meta true ev.s st.tiny),
          hperm', hndec', hbounds', ?_, ?_, ?_⟩
        · intro c hc
          have hne := hnot904 c hc
          have h1 := evSum_append_singleton c.j false done ev
          have h2 := evSum_append_singleton c.j true done ev
          rw [ite_eq_right (by omega), Nat.add_zero] at h1 h2
          rw [h1, h2]; exact hblkpq c hc
        · have h1 := evSum_append_singleton 984 false done ev
          rw [ite_eq_right (by simp [hsub])] at h1
          dsimp only; rw [h1]; omega
        · have h2 := evSum_append_singleton 984 true done ev
          rw [ite_eq_left ⟨hj904.symm, hsub.symm⟩] at h2
          dsimp only; rw [h2]; omega

lemma sameClsMeta_initClassValid {c₀ c : ClassSt} (hm : sameClsMeta c₀ c) (hv : initClassValid c₀) :
    initClassValid c := by
  rcases hm with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rcases hv with ⟨a, b, c1, d1, e1, f1, g1, h1'⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h1]; exact a
  · rw [← h1]; exact b
  · rw [← h1, ← h2, ← h3]; exact c1
  · rw [← h1, ← h4, ← h5]; exact d1
  · rw [← h1, ← h8]; exact e1
  · rw [← h8]; exact f1
  · intro hj; rw [← h1, ← h6, ← h7]; exact g1 (by rw [h1]; exact hj)
  · intro hj; rw [← h6, ← h7]; exact h1' (by rw [h1]; exact hj)

lemma sameClsMeta_initTinyValid {c₀ c : ClassSt} (hm : sameClsMeta c₀ c) (hv : initTinyValid c₀) :
    initTinyValid c := by
  rcases hm with ⟨h1, _, _, _, _, _, _, h8⟩
  rcases hv with ⟨a, b, c1⟩
  exact ⟨by rw [← h1]; exact a, by rw [← h8]; exact b, by rw [← h8]; exact c1⟩

lemma bpsNondecr_ge_head : ∀ (a : EvItem) (l : List EvItem),
    bpsNondecr (a :: l) = true → (∀ e ∈ a :: l, 0 < e.bpd) →
    ∀ e ∈ a :: l, (a.bpn : ℝ) / a.bpd ≤ (e.bpn : ℝ) / e.bpd
  | a, [], _, _, e, he => by
    rcases List.mem_cons.1 he with rfl | h
    · exact le_rfl
    · cases h
  | a, b :: rest, hnd, hpos, e, he => by
    simp only [bpsNondecr, Bool.and_eq_true, Nat.ble_eq] at hnd
    have ha0 : (0 : ℝ) < a.bpd := by exact_mod_cast hpos a (by simp)
    have hb0 : (0 : ℝ) < b.bpd := by exact_mod_cast hpos b (by simp)
    have hab : (a.bpn : ℝ) / a.bpd ≤ (b.bpn : ℝ) / b.bpd := by
      rw [div_le_div_iff₀ ha0 hb0]; exact_mod_cast hnd.1
    rcases List.mem_cons.1 he with rfl | he'
    · exact le_rfl
    · exact le_trans hab (bpsNondecr_ge_head b rest hnd.2 (fun x hx => hpos x (by simp [hx])) e he')

theorem consumeEvs_SweepInv (hrows : checkAllRowsOK = true) (xn xd : Nat) (hxd : 0 < xd) :
    ∀ (evs done : List EvItem) (st st' : SweepState) (todo' : List EvItem) (evIdx evIdx' : Nat),
    SweepInv st done evs →
    (∀ e ∈ done, (e.bpn : ℝ) / e.bpd ≤ (xn : ℝ) / xd) →
    consumeEvs xn xd st evs evIdx = some (st', todo', evIdx') →
    ∃ extra : List EvItem,
      evs = extra ++ todo' ∧
      evIdx' = evIdx + extra.length ∧
      SweepInv st' (done ++ extra) todo' ∧
      (∀ e ∈ done ++ extra, (e.bpn : ℝ) / e.bpd ≤ (xn : ℝ) / xd) ∧
      (∀ e ∈ todo', (xn : ℝ) / xd < (e.bpn : ℝ) / e.bpd)
  | [], done, st, st', todo', evIdx, evIdx', hinv, hdone, h => by
    simp only [consumeEvs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨[], rfl, rfl, by simpa using hinv, by simpa using hdone, fun e he => by simp at he⟩
  | ev :: rest, done, st, st', todo', evIdx, evIdx', hinv, hdone, h => by
    unfold consumeEvs at h
    have hev_pos : 0 < ev.bpd := (hinv.2.2.2.2.1 ev (by simp)).1
    have hxdR : (0 : ℝ) < xd := by exact_mod_cast hxd
    have hevR : (0 : ℝ) < ev.bpd := by exact_mod_cast hev_pos
    cases hble : Nat.ble (ev.bpn * xd) (xn * ev.bpd)
    · rw [hble] at h; dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have hlt : xn * ev.bpd < ev.bpn * xd := by
        have : ¬ (ev.bpn * xd ≤ xn * ev.bpd) := fun hl => by
          rw [Nat.ble_eq.mpr hl] at hble; cases hble
        omega
      have hhead : (xn : ℝ) / xd < (ev.bpn : ℝ) / ev.bpd := by
        rw [div_lt_div_iff₀ hxdR hevR]; exact_mod_cast hlt
      have hge := bpsNondecr_ge_head ev rest hinv.2.2.2.1
        (fun e he => (hinv.2.2.2.2.1 e (by simp [he])).1)
      exact ⟨[], rfl, rfl, by simpa using hinv, by simpa using hdone, fun e he => lt_of_lt_of_le hhead (hge e he)⟩
    · rw [hble] at h; dsimp only at h
      cases happ : applyEv st ev with
      | none => rw [happ] at h; cases h
      | some st1 =>
        rw [happ] at h; dsimp only at h
        have hev_le : (ev.bpn : ℝ) / ev.bpd ≤ (xn : ℝ) / xd := by
          rw [div_le_div_iff₀ hevR hxdR]; exact_mod_cast Nat.ble_eq.mp hble
        have hdone1 : ∀ e ∈ done ++ [ev], (e.bpn : ℝ) / e.bpd ≤ (xn : ℝ) / xd := by
          intro e he
          rcases List.mem_append.1 he with h1 | h2
          · exact hdone e h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hev_le
        have hinv1 := applyEv_SweepInv hrows hinv happ
        obtain ⟨extra', hsplit, hidx, hinv', hdone', htodo'⟩ :=
          consumeEvs_SweepInv hrows xn xd hxd rest (done ++ [ev]) st1 st' todo' (evIdx + 1) evIdx' hinv1 hdone1 h
        refine ⟨ev :: extra', by simp [hsplit], by simp [hidx]; omega, ?_, ?_, htodo'⟩
        · simpa [List.append_assoc] using hinv'
        · simpa [List.append_assoc] using hdone'

lemma list_take_drop_split {α : Type*} (l extra todo : List α) (i : Nat)
    (h : l.drop i = extra ++ todo) :
    l.take i ++ extra = l.take (i + extra.length) ∧ todo = l.drop (i + extra.length) := by
  have h1 : (l.drop i).take extra.length = extra := by rw [h]; exact List.take_left
  have h2 : (l.drop i).drop extra.length = todo := by rw [h]; exact List.drop_left
  refine ⟨?_, ?_⟩
  · rw [List.take_add, h1]
  · rw [← h2, List.drop_drop, Nat.add_comm]

lemma applyPQListAux_of_map : ∀ (cs₁ cs₂ acc : List ClassSt) (rest : List (Nat × Nat)),
    List.Forall₂ sameClsMeta cs₁ cs₂ →
    applyPQListAux acc cs₁ (cs₂.map (fun c => (c.P, c.Q)) ++ rest) = some (acc.reverse ++ cs₂, rest)
  | [], [], acc, rest, List.Forall₂.nil => by simp [applyPQListAux]
  | c₁ :: cs₁, c₂ :: cs₂, acc, rest, List.Forall₂.cons hmeta hrest => by
    have hupd : ({ c₁ with P := c₂.P, Q := c₂.Q } : ClassSt) = c₂ := by
      rcases c₁ with ⟨j1, bjn1, bjd1, ubn1, ubd1, dn1, dd1, M1, P1, Q1⟩
      rcases c₂ with ⟨j2, bjn2, bjd2, ubn2, ubd2, dn2, dd2, M2, P2, Q2⟩
      rcases hmeta with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl
    have ih := applyPQListAux_of_map cs₁ cs₂ (c₂ :: acc) rest hrest
    simp only [List.map_cons, List.cons_append, applyPQListAux, hupd]
    simpa [List.reverse_cons, List.append_assoc] using ih

lemma applyPQBlocksAux_of_extract : ∀ (b₁ b₂ acc : List (Nat × List ClassSt)),
    sameSkeleton b₁ b₂ →
    applyPQBlocksAux acc b₁ (extractClsPQ b₂) = some (acc.reverse ++ b₂)
  | [], [], acc, List.Forall₂.nil => by simp [extractClsPQ, applyPQBlocksAux]
  | (m₁, cs₁) :: b₁, (m₂, cs₂) :: b₂, acc, List.Forall₂.cons ⟨hm, hcs⟩ hrest => by
    dsimp only at hm; subst hm
    have hlst := applyPQListAux_of_map cs₁ cs₂ [] (extractClsPQ b₂) hcs
    simp only [List.reverse_nil, List.nil_append] at hlst
    have ih := applyPQBlocksAux_of_extract b₁ b₂ ((m₁, cs₂) :: acc) hrest
    simp only [extractClsPQ, applyPQBlocksAux, hlst]
    simpa [List.reverse_cons, List.append_assoc] using ih

theorem applyChunkPt_eq_of_extract (st : SweepState) (cp : ChunkPt)
    (hskel : sameSkeleton initSweepState.blocks st.blocks)
    (htiny : sameClsMeta initSweepState.tiny st.tiny)
    (hcls : extractClsPQ st.blocks = cp.clsPQ)
    (htpq : (st.tiny.P, st.tiny.Q) = cp.tinyPQ) :
    applyChunkPt cp = some st := by
  unfold applyChunkPt
  rw [← hcls]
  have hb := applyPQBlocksAux_of_extract initSweepState.blocks st.blocks [] hskel
  simp only [List.reverse_nil, List.nil_append] at hb
  rw [hb]
  dsimp only
  congr 1
  rcases st with ⟨blocks, tiny⟩
  dsimp only at htpq
  rw [← htpq]; dsimp only
  rcases htiny with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  cases h_it : tiny with
  | mk j2 bjn2 bjd2 ubn2 ubd2 dn2 dd2 M2 P2 Q2 =>
    simp only [h_it] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    simp [h1, h2, h3, h4, h5, h6, h7, h8]

theorem applyChunkPt_cp0 : applyChunkPt cp0 = some initSweepState :=
  applyChunkPt_eq_of_extract initSweepState cp0 (sameSkeleton_refl _) (sameClsMeta_refl _) rfl rfl

noncomputable def evCharge (t w : ℝ) (ev : EvItem) : ℝ :=
  match ev.isSub with
  | false => if (ev.bpn : ℝ) / ev.bpd < t then (ev.s : ℝ) else (ev.s : ℝ) * w
  | true => if (ev.bpn : ℝ) / ev.bpd < t then (ev.s : ℝ) * (1 - w) else (ev.s : ℝ)

noncomputable def evChargeSum (j : Nat) (t w : ℝ) : List EvItem → ℝ
  | [] => 0
  | ev :: rest => (if Nat.beq ev.j j then evCharge t w ev else 0) + evChargeSum j t w rest

lemma evChargeSum_append (j : Nat) (t w : ℝ) : ∀ a b : List EvItem,
    evChargeSum j t w (a ++ b) = evChargeSum j t w a + evChargeSum j t w b
  | [], _ => by simp [evChargeSum]
  | ev :: a, b => by
    simp only [List.cons_append, evChargeSum, evChargeSum_append j t w a b]
    ring

lemma evChargeSum_perm (j : Nat) (t w : ℝ) {a b : List EvItem} (h : a.Perm b) :
    evChargeSum j t w a = evChargeSum j t w b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [evChargeSum, ih]
  | swap x y l => simp only [evChargeSum]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma evChargeSum_eq_filter (j : Nat) (t w : ℝ) : ∀ l : List EvItem,
    evChargeSum j t w l = evChargeSum j t w (l.filter (fun ev => Nat.beq ev.j j))
  | [] => rfl
  | ev :: l => by
    by_cases hj : ev.j = j
    · simp [evChargeSum, nat_beq_true hj, evChargeSum_eq_filter j t w l]
    · simp [evChargeSum, nat_beq_false hj, evChargeSum_eq_filter j t w l]

lemma evCharge_mkVolEv (j : Nat) (vol : Nat × Nat) (s : Nat) (t w : ℝ)
    (hpos : 0 < vol.2) (hle : vol.1 ≤ vol.2)
    (hne : t ≠ ((mkVolEv j vol s).bpn : ℝ) / (mkVolEv j vol s).bpd) :
    evCharge t w (mkVolEv j vol s) = (s : ℝ) * chargeOf t w ((vol.1 : ℝ) / vol.2) := by
  have hden : (0 : ℝ) < vol.2 := by exact_mod_cast hpos
  by_cases hlt2 : vol.2 < 2 * vol.1
  · have hbl : Nat.blt vol.2 (2 * vol.1) = true := Nat.ble_eq.mpr hlt2
    simp only [mkVolEv, hbl, chargeOf, evCharge] at hne ⊢
    have hposv : (1 / 2 : ℝ) < (vol.1 : ℝ) / vol.2 := by
      rw [div_lt_div_iff₀ (by norm_num) hden]
      exact_mod_cast (by omega : 1 * vol.2 < vol.1 * 2)
    rw [ite_eq_left hposv]
    have hsubR : ((vol.2 - vol.1 : Nat) : ℝ) / vol.2 = 1 - (vol.1 : ℝ) / vol.2 := by
      rw [Nat.cast_sub hle]; field_simp
    rw [hsubR]
    have hlt_iff : (1 - (vol.1 : ℝ) / vol.2 < t) ↔ (1 - t ≤ (vol.1 : ℝ) / vol.2) := by
      constructor
      · intro h; linarith
      · intro h
        have hne' : 1 - t ≠ (vol.1 : ℝ) / vol.2 := fun heq => hne (by linarith [hsubR, heq])
        linarith [lt_of_le_of_ne h hne']
    by_cases hlt : 1 - (vol.1 : ℝ) / vol.2 < t
    · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.1 hlt), mul_one]
    · rw [ite_eq_right hlt, ite_eq_right (mt hlt_iff.2 hlt)]
  · have hbl : Nat.blt vol.2 (2 * vol.1) = false := by
      cases hb : Nat.blt vol.2 (2 * vol.1)
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) hlt2
    simp only [mkVolEv, hbl, chargeOf, evCharge] at hne ⊢
    have hnot : ¬ (1 / 2 : ℝ) < (vol.1 : ℝ) / vol.2 := by
      rw [div_lt_div_iff₀ (by norm_num) hden]
      exact_mod_cast (by omega : ¬ (1 * vol.2 < vol.1 * 2))
    rw [ite_eq_right hnot]
    have hlt_iff : ((vol.1 : ℝ) / vol.2 < t) ↔ ((vol.1 : ℝ) / vol.2 ≤ t) := by
      constructor
      · exact le_of_lt
      · intro h
        exact lt_of_le_of_ne h hne.symm
    by_cases hlt : (vol.1 : ℝ) / vol.2 < t
    · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.1 hlt)]
    · rw [ite_eq_right hlt, ite_eq_right (mt hlt_iff.2 hlt), mul_one]

lemma items_evChargeSum (j : Nat) (bp : Nat × Nat) (t w : ℝ) :
    ∀ items : List (Nat × Nat × Nat × Nat),
    (∀ e ∈ items, 0 < (rowVol j bp e).2 ∧ (rowVol j bp e).1 ≤ (rowVol j bp e).2 ∧
      t ≠ ((mkVolEv j (rowVol j bp e) e.2.2.2).bpn : ℝ) / (mkVolEv j (rowVol j bp e) e.2.2.2).bpd) →
    evChargeSum j t w (items.map (fun e => mkVolEv j (rowVol j bp e) e.2.2.2)) =
      (items.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (((rowVol j bp e).1 : ℝ) / (rowVol j bp e).2))).sum
  | [], _ => rfl
  | e :: items, h => by
    rw [List.map_cons, evChargeSum, List.map_cons, List.sum_cons]
    have he := h e (by simp)
    rw [mkVolEv_j, ite_eq_left (nat_beq_true rfl), evCharge_mkVolEv j (rowVol j bp e) e.2.2.2 t w he.1 he.2.1 he.2.2]
    rw [items_evChargeSum j bp t w items (fun e' he' => h e' (by simp [he']))]

lemma evChargeSum_done (j : Nat) (t w : ℝ) : ∀ l : List EvItem,
    (∀ e ∈ l, (e.bpn : ℝ) / e.bpd < t) →
    evChargeSum j t w l = (evSum j false l : ℝ) + (evSum j true l : ℝ) * (1 - w)
  | [], _ => by simp [evChargeSum, evSum]
  | ev :: l, h => by
    have he := h ev (by simp)
    have ih := evChargeSum_done j t w l (fun e' he' => h e' (by simp [he']))
    simp only [evChargeSum, evSum, Nat.cast_add]
    rw [ih]
    by_cases hj : ev.j = j <;> cases hs : ev.isSub
    · simp [nat_beq_true hj, hs, evCharge, he, Bool.beq]; ring
    · simp [nat_beq_true hj, hs, evCharge, he, Bool.beq]; ring
    · simp [nat_beq_false hj]
    · simp [nat_beq_false hj]

lemma evChargeSum_todo (j : Nat) (t w : ℝ) : ∀ l : List EvItem,
    (∀ e ∈ l, t < (e.bpn : ℝ) / e.bpd) →
    evChargeSum j t w l = (evSum j true l : ℝ) + (evSum j false l : ℝ) * w
  | [], _ => by simp [evChargeSum, evSum]
  | ev :: l, h => by
    have he := h ev (by simp)
    have hn : ¬ ((ev.bpn : ℝ) / ev.bpd < t) := not_lt_of_ge (le_of_lt he)
    have ih := evChargeSum_todo j t w l (fun e' he' => h e' (by simp [he']))
    simp only [evChargeSum, evSum, Nat.cast_add]
    rw [ih]
    by_cases hj : ev.j = j <;> cases hs : ev.isSub
    · simp [nat_beq_true hj, hs, evCharge, hn, Bool.beq]; ring
    · simp [nat_beq_true hj, hs, evCharge, hn, Bool.beq]; ring
    · simp [nat_beq_false hj]
    · simp [nat_beq_false hj]

lemma charge_sum_eq_PQ_aux (hrows : checkAllRowsOK = true) (t w : ℝ)
    {j : Nat} (hj2 : 2 ≤ j) (hj904 : j ≤ 984)
    {done todo : List EvItem} (hperm : (done ++ todo).Perm (canonEvs.map (·.1)))
    (hd : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t) (ht : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd)
    (P Q : Nat)
    (hP : P = evSum j true (canonEvs.map (·.1)) + evSum j false done)
    (hQ : Q + evSum j true done = evSum j true (canonEvs.map (·.1)) + evSum j false (canonEvs.map (·.1))) :
    ((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (((rowVol j (bL.getD (j - 1) (0, 1)) e).1 : ℝ) / (rowVol j (bL.getD (j - 1) (0, 1)) e).2))).sum =
      (P : ℝ) * (1 - w) + (Q : ℝ) * w := by
  have hinfo := checkAllRowsOK_spec hrows
  have hce : evChargeSum j t w (canonEvs.map (·.1)) =
      evChargeSum j t w done + evChargeSum j t w todo := by
    rw [← evChargeSum_perm j t w hperm, evChargeSum_append]
  have ht_all : evSum j true (canonEvs.map (·.1)) = evSum j true done + evSum j true todo := by
    rw [← evSum_perm j true hperm, evSum_append]
  have hf_all : evSum j false (canonEvs.map (·.1)) = evSum j false done + evSum j false todo := by
    rw [← evSum_perm j false hperm, evSum_append]
  have hne_ce : ∀ ev ∈ canonEvs.map (·.1), t ≠ (ev.bpn : ℝ) / ev.bpd := by
    intro ev hev
    rw [← hperm.mem_iff, List.mem_append] at hev
    rcases hev with h1 | h2
    · exact ne_of_gt (hd ev h1)
    · exact ne_of_lt (ht ev h2)
  have hclass_perm := canonEvs_class_perm hinfo hrows j hj2 hj904
  have hitems : ((classRow j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (((rowVol j (bL.getD (j - 1) (0, 1)) e).1 : ℝ) / (rowVol j (bL.getD (j - 1) (0, 1)) e).2))).sum =
      evChargeSum j t w (canonEvs.map (·.1)) := by
    rw [evChargeSum_eq_filter, evChargeSum_perm j t w hclass_perm]
    symm
    apply items_evChargeSum j (bL.getD (j - 1) (0, 1)) t w
    intro e he
    have hmf : mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2 ∈
        (canonEvs.map (·.1)).filter (fun ev => Nat.beq ev.j j) :=
      hclass_perm.mem_iff.2 (List.mem_map_of_mem he)
    have hmem : mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2 ∈ canonEvs.map (·.1) :=
      (List.mem_filter.1 hmf).1
    refine ⟨?_, ?_, hne_ce _ hmem⟩
    · by_cases h904 : j = 984
      · subst h904
        obtain ⟨h1, h2⟩ := hinfo.tinyRes e he
        have hvr := hinfo.resPos (resL.getD (e.1 - 1) (0, 1)) (getD_mem (by omega))
        simpa [rowVol] using hvr.1
      · have hbp := hinfo.bPos (bL.getD (j - 1) (0, 1)) (getD_mem (by rw [hinfo.bLen]; omega))
        simpa [rowVol, nat_beq_false h904] using hbp.1
    · by_cases h904 : j = 984
      · subst h904
        obtain ⟨h1, h2⟩ := hinfo.tinyRes e he
        have hvr := hinfo.resPos (resL.getD (e.1 - 1) (0, 1)) (getD_mem (by omega))
        simpa [rowVol] using hvr.2.2
      · have hsm := hinfo.smallPos j hj2 (by omega) e he
        simpa [rowVol, nat_beq_false h904] using hsm.2
  rw [hitems, hce, evChargeSum_done j t w done hd, evChargeSum_todo j t w todo ht]
  have hP' : (P : ℝ) = (evSum j true done : ℝ) + evSum j true todo + evSum j false done := by
    exact_mod_cast hP.trans (by rw [ht_all])
  have hQ' : (Q : ℝ) + evSum j true done = (evSum j true done : ℝ) + evSum j true todo +
      (evSum j false done + evSum j false todo) := by
    exact_mod_cast hQ.trans (by rw [ht_all, hf_all])
  have hQ'' : (Q : ℝ) = (evSum j true todo : ℝ) + evSum j false done + evSum j false todo := by
    linarith [hQ']
  rw [hP', hQ'']
  ring

theorem charge_sum_eq_PQ (hrows : checkAllRowsOK = true) {st : SweepState} {done todo : List EvItem}
    (hinv : SweepInv st done todo) (t w : ℝ)
    (hd : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t) (ht : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd) :
    (∀ c ∈ flatCls st.blocks, initClassValid c ∧
      ((classRow c.j).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (e.1 * tbl.ub c.j))).sum =
        (c.P : ℝ) * (1 - w) + (c.Q : ℝ) * w) ∧
    (initTinyValid st.tiny ∧
      ((classRow 984).2.map (fun e => (e.2.2.2 : ℝ) * chargeOf t w (tbl.T e.1))).sum =
        (st.tiny.P : ℝ) * (1 - w) + (st.tiny.Q : ℝ) * w) := by
  have hspec := initSweepState_spec hrows
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨c₀, hc₀, hm⟩ := forall₂_mem_right (sameSkeleton_flatCls_forall hinv.1) c hc
    have hcv := sameClsMeta_initClassValid hm (hspec.2.2.1 c₀ hc₀).1
    obtain ⟨hcP, hcQ⟩ := hinv.2.2.2.2.2.1 c hc
    have hjne : Nat.beq c.j 984 = false := nat_beq_false (by have := hcv.2.1; omega)
    have hvol : ∀ e : Nat × Nat × Nat × Nat,
        ((rowVol c.j (bL.getD (c.j - 1) (0, 1)) e).1 : ℝ) / (rowVol c.j (bL.getD (c.j - 1) (0, 1)) e).2 =
          (e.1 : ℝ) * tbl.ub c.j := by
      intro e
      simp only [rowVol, hjne]
      show ((e.1 * (bL.getD (c.j - 1) (0, 1)).1 : Nat) : ℝ) / (bL.getD (c.j - 1) (0, 1)).2 =
        (e.1 : ℝ) * (q (bL.getD (c.j - 1) (0, 1)))
      unfold q; push_cast; ring
    have heq := charge_sum_eq_PQ_aux hrows t w hcv.1 (by have := hcv.2.1; omega) hinv.2.2.1 hd ht c.P c.Q hcP hcQ
    refine ⟨hcv, ?_⟩
    rw [← heq]; congr 1
    apply List.map_congr_left; intro e _; rw [hvol e]
  · have htv := sameClsMeta_initTinyValid hinv.2.1 hspec.2.2.2.1
    have hvol : ∀ e : Nat × Nat × Nat × Nat,
        ((rowVol 984 (bL.getD (984 - 1) (0, 1)) e).1 : ℝ) / (rowVol 984 (bL.getD (984 - 1) (0, 1)) e).2 =
          tbl.T e.1 := by
      intro e
      simp only [rowVol, nat_beq_true rfl, ↓reduceIte]
      rfl
    have heq := charge_sum_eq_PQ_aux hrows t w (by omega) le_rfl hinv.2.2.1 hd ht st.tiny.P st.tiny.Q
      hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2
    refine ⟨htv, heq⟩

lemma fracRed_eq (n d : Nat) (hd : 0 < d) :
    0 < (fracRed n d).2 ∧ ((fracRed n d).1 : ℝ) / (fracRed n d).2 = (n : ℝ) / d := by
  unfold fracRed
  set g := Nat.gcd n d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hd
  have hgd : g ∣ d := Nat.gcd_dvd_right n d
  have hgn : g ∣ n := Nat.gcd_dvd_left n d
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos
  refine ⟨hdg_pos, ?_⟩
  have h1 : ((n / g : Nat) : ℝ) * g = n := by exact_mod_cast Nat.div_mul_cancel hgn
  have h2 : ((d / g : Nat) : ℝ) * g = d := by exact_mod_cast Nat.div_mul_cancel hgd
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdg0 : ((d / g : Nat) : ℝ) ≠ 0 := by exact_mod_cast hdg_pos.ne'
  rw [div_eq_div_iff hdg0 hd0]
  calc ((n / g : Nat) : ℝ) * d = ((n / g : Nat) : ℝ) * (((d / g : Nat) : ℝ) * g) := by rw [h2]
    _ = (((n / g : Nat) : ℝ) * g) * (d / g : Nat) := by ring
    _ = (n : ℝ) * (d / g : Nat) := by rw [h1]

lemma le_ceilDiv_mul (a d : Nat) (hd : 0 < d) : a ≤ ((a + d - 1) / d) * d := by
  have hmod := Nat.mod_lt (a + d - 1) hd
  have hdiv := Nat.div_add_mod (a + d - 1) d
  have hcomm : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := Nat.mul_comm _ _
  omega

lemma Bn_pos : 0 < Bn := by decide
lemma Bd_pos : 0 < Bd := by decide
lemma Rd_pos : 0 < Rd := by decide
lemma SV_pos : 0 < SV := by decide

theorem tinyD_le_Deff (hrows : checkAllRowsOK = true) {st : SweepState} {done todo : List EvItem}
    (hinv : SweepInv st done todo) (wn wd fn fd : Nat)
    (hwd : 0 < wd) (hwn : wn ≤ wd) (hfd : 0 < fd) (t : ℝ)
    (hd : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd < t) (ht : ∀ e ∈ todo, t < (e.bpn : ℝ) / e.bpd) :
    ((fn : ℝ) / fd) * tbl.tinyD t ((wn : ℝ) / wd) ≤
      ((fn * (st.tiny.P * (wd - wn) + st.tiny.Q * wn) * Bd : Nat) : ℝ) /
        (fd * st.tiny.M * wd * Bn) := by
  have hinfo := checkAllRowsOK_spec hrows
  obtain ⟨htv, hsum_tiny⟩ := (charge_sum_eq_PQ hrows hinv t ((wn : ℝ) / wd) hd ht).2
  have hsum := tinySum_eq_classSum hinfo t ((wn : ℝ) / wd)
  have htb : (Bn : ℝ) / Bd ≤ tbl.tinyB := tinyB_ge_exact
  have hBnR : (0 : ℝ) < Bn := by exact_mod_cast Bn_pos
  have hBdR : (0 : ℝ) < Bd := by exact_mod_cast Bd_pos
  have hwdR : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hfdR : (0 : ℝ) < fd := by exact_mod_cast hfd
  have hMR : (0 : ℝ) < st.tiny.M := by exact_mod_cast htv.2.2
  have hnum_eq : ((st.tiny.P : ℝ) * (1 - (wn : ℝ) / wd) + (st.tiny.Q : ℝ) * ((wn : ℝ) / wd)) =
      ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / wd := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hwn]
    field_simp
  have hnum_nonneg : 0 ≤ ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) := by positivity
  have htb_pos : 0 < (Bn : ℝ) / Bd := div_pos hBnR hBdR
  have htiny_eq : tbl.tinyD t ((wn : ℝ) / wd) =
      ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / tbl.tinyB := by
    unfold Table.tinyD
    rw [hsum, hsum_tiny, ← htv.2.1, hnum_eq]; ring
  rw [htiny_eq]
  have hstep : ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / tbl.tinyB ≤
      ((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / ((Bn : ℝ) / Bd) := by
    apply div_le_div_of_nonneg_left (div_nonneg hnum_nonneg (mul_nonneg hMR.le hwdR.le)) htb_pos htb
  have hf_nn : 0 ≤ (fn : ℝ) / fd := div_nonneg (Nat.cast_nonneg _) hfdR.le
  calc ((fn : ℝ) / fd) * (((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / tbl.tinyB)
      ≤ ((fn : ℝ) / fd) * (((st.tiny.P * (wd - wn) + st.tiny.Q * wn : Nat) : ℝ) / (st.tiny.M * wd) / ((Bn : ℝ) / Bd)) :=
        mul_le_mul_of_nonneg_left hstep hf_nn
    _ = ((fn * (st.tiny.P * (wd - wn) + st.tiny.Q * wn) * Bd : Nat) : ℝ) / (fd * st.tiny.M * wd * Bn) := by
        push_cast; field_simp

theorem D_eff_le_Dint (tnRaw tdRaw : Nat) (htd : 0 < tdRaw) :
    (tnRaw : ℝ) / tdRaw ≤ (((SV * tnRaw + tdRaw - 1) / tdRaw : Nat) : ℝ) / SV := by
  have hceil := le_ceilDiv_mul (SV * tnRaw) tdRaw htd
  have htdR : (0 : ℝ) < tdRaw := by exact_mod_cast htd
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  rw [div_le_div_iff₀ htdR hSVR]
  have hmul : ((SV : ℝ) * tnRaw) ≤ ((((SV * tnRaw + tdRaw - 1) / tdRaw : Nat) : ℝ) * tdRaw) := by
    exact_mod_cast hceil
  linarith

theorem w_int_upper_sound (P Q wn wd : Nat) (hwd : 0 < wd) (hwn : wn ≤ wd) :
    let wLo := (SV * wn) / wd
    let wHi := (SV * wn + wd - 1) / wd
    let wUse := if Nat.ble P Q then wHi else wLo
    wUse ≤ SV ∧
    ((wn : ℝ) / wd ≤ (wHi : ℝ) / SV) ∧
    ((P : ℝ) * (1 - (wn : ℝ) / wd) + (Q : ℝ) * ((wn : ℝ) / wd) ≤
      ((P * (SV - wUse) + Q * wUse : Nat) : ℝ) / SV) := by
  intro wLo wHi wUse
  have hwHi_le : wHi ≤ SV := by
    have hlt : SV * wn + wd - 1 < (SV + 1) * wd := by
      have hm : SV * wn ≤ SV * wd := Nat.mul_le_mul_left SV hwn
      have : (SV + 1) * wd = SV * wd + wd := by ring
      omega
    have hdiv := (Nat.div_lt_iff_lt_mul hwd).2 hlt
    omega
  have hwLo_le : wLo ≤ SV := by
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm SV wn]; exact Nat.mul_le_mul_right SV hwn)
  have hwUse_le : wUse ≤ SV := by
    dsimp only [wUse]; split_ifs <;> assumption
  have hwdR : (0 : ℝ) < wd := by exact_mod_cast hwd
  have hSVR : (0 : ℝ) < SV := by exact_mod_cast SV_pos
  have hw_le_hi : (wn : ℝ) / wd ≤ (wHi : ℝ) / SV := by
    rw [div_le_div_iff₀ hwdR hSVR]
    have hc : (SV : ℝ) * wn ≤ (wHi : ℝ) * wd := by exact_mod_cast le_ceilDiv_mul (SV * wn) wd hwd
    linarith
  have hlo_le_w : (wLo : ℝ) / SV ≤ (wn : ℝ) / wd := by
    rw [div_le_div_iff₀ hSVR hwdR]
    have hd : (wLo : ℝ) * wd ≤ SV * wn := by exact_mod_cast Nat.div_mul_le_self (SV * wn) wd
    linarith
  refine ⟨hwUse_le, hw_le_hi, ?_⟩
  have hrhs : ((P * (SV - wUse) + Q * wUse : Nat) : ℝ) / SV =
      (P : ℝ) * (1 - (wUse : ℝ) / SV) + (Q : ℝ) * ((wUse : ℝ) / SV) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hwUse_le]
    field_simp
  rw [hrhs]
  cases hble : Nat.ble P Q
  · have hqp : (Q : ℝ) ≤ P := by
      have : ¬ (P ≤ Q) := fun h => by rw [Nat.ble_eq.mpr h] at hble; cases hble
      exact_mod_cast Nat.le_of_not_le this
    have hu : wUse = wLo := by simp [wUse, hble]
    rw [hu]
    nlinarith [hlo_le_w, hqp]
  · have hpq : (P : ℝ) ≤ Q := by exact_mod_cast Nat.ble_eq.mp hble
    have hu : wUse = wHi := by simp [wUse, hble]
    rw [hu]
    nlinarith [hw_le_hi, hpq]

end C94.Cert
