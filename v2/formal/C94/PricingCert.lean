-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceRows

@[expose] public section
namespace C94.Cert
set_option maxRecDepth 200000
set_option Elab.async false
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

/-- Soundness of `checkG2ChunkAux` across an arbitrary list of rows. -/
theorem checkG2ChunkAux_sound (hrows : checkAllRowsOK = true) :
    ∀ (rows : List DualRow) (idx : Nat) (st : SweepState) (done evs : List EvItem)
      (evIdx prevYn prevYd : Nat) (tinyC : List (Nat × Nat × Nat))
      (exC : List (Nat × Bool)) (spC : List (Nat × Bool × List (Nat × Nat × Nat)))
      (endIdx : Nat) (stEnd : SweepState) (evIdxEnd ynEnd ydEnd : Nat),
    0 < prevYd →
    SweepInv st done evs →
    (∀ e ∈ done, (e.bpn : ℝ) / e.bpd ≤ (prevYn : ℝ) / prevYd) →
    checkG2ChunkAux idx rows st evs evIdx prevYn prevYd tinyC exC spC =
      some (endIdx, stEnd, evIdxEnd, ynEnd, ydEnd) →
    ∃ extra todoEnd : List EvItem,
      evs = extra ++ todoEnd ∧
      evIdxEnd = evIdx + extra.length ∧
      0 < ydEnd ∧
      SweepInv stEnd (done ++ extra) todoEnd ∧
      (∀ e ∈ done ++ extra, (e.bpn : ℝ) / e.bpd ≤ (ynEnd : ℝ) / ydEnd) ∧
      (∀ t : ℝ, (prevYn : ℝ) / prevYd < t → t < (ynEnd : ℝ) / ydEnd →
        (∀ r ∈ rows, t ≠ (r.yn : ℝ) / r.yd) →
        ∃ rp : RowParams, RowValid tbl t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd)
  | [], idx, st, done, evs, evIdx, prevYn, prevYd, tinyC, exC, spC, endIdx, stEnd, evIdxEnd, ynEnd, ydEnd,
      hprevYd, hinv, hdone, hok => by
    simp only [checkG2ChunkAux, Option.some.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨_, rfl, rfl, rfl, rfl⟩
    refine ⟨[], evs, rfl, rfl, hprevYd, by simpa using hinv, by simpa using hdone, ?_⟩
    intro t ht_lo ht_hi _
    linarith
  | r :: rest, idx, st, done, evs, evIdx, prevYn, prevYd, tinyC, exC, spC, endIdx, stEnd, evIdxEnd, ynEnd, ydEnd,
      hprevYd, hinv, hdone, hok => by
    rw [checkG2ChunkAux_cons] at hok
    dsimp +zetaHave only at hok
    set tf := nextTinyF idx tinyC
    set fn := tf.1
    set fd := tf.2.1
    set tinyC' := tf.2.2
    cases hcons : consumeEvs r.xn r.xd st evs evIdx with
    | none => rw [hcons] at hok; simp at hok
    | some consRes =>
      rcases consRes with ⟨st', todo', evIdx'⟩
      rw [hcons] at hok; dsimp +zetaHave only at hok
      cases hbas : checkBasicRow r prevYn prevYd fn fd todo' with
      | false => rw [hbas] at hok; simp at hok
      | true =>
        rw [hbas] at hok; simp only [↓reduceIte] at hok
        set phU := popHint idx false exC spC
        set exU := phU.1
        set spU := phU.2.1
        set ex1 := phU.2.2.1
        set sp1 := phU.2.2.2
        set phG := if Nat.beq r.k 984 then (false, none, ex1, sp1) else popHint idx true ex1 sp1
        set exG := phG.1
        set spG := phG.2.1
        set ex2 := phG.2.2.1
        set sp2 := phG.2.2.2
        cases hcore : checkRowG2Core r st' fn fd exU spU exG spG with
        | false => rw [hcore] at hok; simp at hok
        | true =>
          rw [hcore] at hok; simp only [↓reduceIte] at hok
          have hbf := chkBasicRow_facts r prevYn prevYd fn fd todo' hbas
          rcases hbf with ⟨hxpos, hypos, _, _, _, _, hxy_nat, hprev_eq, _, _, _, _, _, htodo_hd, _, _⟩
          have hprev_div : (prevYn : ℝ) / prevYd = (r.xn : ℝ) / r.xd := by
            rw [div_eq_div_iff (by exact_mod_cast hprevYd.ne') (by exact_mod_cast hxpos.ne')]
            exact_mod_cast hprev_eq.symm
          have hxy_div : (r.xn : ℝ) / r.xd < (r.yn : ℝ) / r.yd := by
            rw [div_lt_div_iff₀ (by exact_mod_cast hxpos) (by exact_mod_cast hypos)]
            exact_mod_cast hxy_nat
          have hdone_r : ∀ e ∈ done, (e.bpn : ℝ) / e.bpd ≤ (r.xn : ℝ) / r.xd := by
            intro e he; rw [← hprev_div]; exact hdone e he
          obtain ⟨extra₁, hevs₁, hevIdx₁, hinv₁, hdone₁, _⟩ :=
            consumeEvs_SweepInv hrows r.xn r.xd hxpos evs done st st' todo' evIdx evIdx' hinv hdone_r hcons
          have hdone₁_y : ∀ e ∈ done ++ extra₁, (e.bpn : ℝ) / e.bpd ≤ (r.yn : ℝ) / r.yd :=
            fun e he => le_trans (hdone₁ e he) hxy_div.le
          obtain ⟨extra₂, todoEnd, hevs₂, hevIdx₂, hydEnd, hinvEnd, hdoneEnd, hcover_rest⟩ :=
            checkG2ChunkAux_sound hrows rest (idx + 1) st' (done ++ extra₁) todo' evIdx' r.yn r.yd
              tinyC' ex2 sp2 endIdx stEnd evIdxEnd ynEnd ydEnd hypos hinv₁ hdone₁_y hok
          refine ⟨extra₁ ++ extra₂, todoEnd, ?_, ?_, hydEnd, ?_, ?_, ?_⟩
          · rw [hevs₁, hevs₂, List.append_assoc]
          · rw [hevIdx₂, hevIdx₁, List.length_append, Nat.add_assoc]
          · simpa only [← List.append_assoc] using hinvEnd
          · simpa only [← List.append_assoc] using hdoneEnd
          · intro t ht_lo ht_hi hne
            have hne_r : t ≠ (r.yn : ℝ) / r.yd := hne r (by simp)
            rcases lt_or_gt_of_ne hne_r with ht_lt_r | ht_gt_r
            · have ht_gt_x : (r.xn : ℝ) / r.xd < t := by rw [← hprev_div]; exact ht_lo
              have hd_lt : ∀ e ∈ done ++ extra₁, (e.bpn : ℝ) / e.bpd < t :=
                fun e he => lt_of_le_of_lt (hdone₁ e he) ht_gt_x
              have ht_lt : ∀ e ∈ todo', t < (e.bpn : ℝ) / e.bpd := by
                cases htd : todo' with
                | nil => intro e he; cases he
                | cons a l =>
                  intro e he
                  have ha_mem : a ∈ (todo' : List EvItem).head? := by rw [htd]; rfl
                  have hya := htodo_hd a ha_mem
                  have hpos_all : ∀ e' ∈ a :: l, 0 < e'.bpd := by
                    intro e' he'
                    exact (hinv₁.2.2.2.2.1 e' (List.mem_append_right _ (by rw [htd]; exact he'))).1
                  have ha_div : (r.yn : ℝ) / r.yd ≤ (a.bpn : ℝ) / a.bpd := by
                    rw [div_le_div_iff₀ (by exact_mod_cast hypos) (by exact_mod_cast (hpos_all a (by simp)))]
                    exact_mod_cast hya
                  have hnd_a : bpsNondecr (a :: l) = true := by rw [← htd]; exact hinv₁.2.2.2.1
                  have hle_e := bpsNondecr_ge_head a l hnd_a hpos_all e he
                  exact lt_of_lt_of_le ht_lt_r (le_trans ha_div hle_e)
              exact ⟨mkRP r fn fd, checkRowG2Core_sound hrows hinv₁ r hbas hcore ht_gt_x ht_lt_r hd_lt ht_lt⟩
            · exact hcover_rest t ht_gt_r ht_hi (fun r' hr' => hne r' (by simp [hr']))

/-- Soundness of one verified checkpoint chunk `checkG2Chunk startPt endPt = true`. -/
theorem checkG2Chunk_sound (hrows : checkAllRowsOK = true) (startPt endPt : ChunkPt)
    (st0 : SweepState) (happly0 : applyChunkPt startPt = some st0)
    (hinv0 : SweepInv st0 (evList.take startPt.evIdx) (evList.drop startPt.evIdx))
    (hidx0 : startPt.evIdx ≤ evList.length)
    (hyd0 : 0 < startPt.prevYd)
    (hdone0 : ∀ e ∈ evList.take startPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (startPt.prevYn : ℝ) / startPt.prevYd)
    (hchk : checkG2Chunk startPt endPt = true) :
    ∃ stEnd : SweepState,
      applyChunkPt endPt = some stEnd ∧
      SweepInv stEnd (evList.take endPt.evIdx) (evList.drop endPt.evIdx) ∧
      endPt.evIdx ≤ evList.length ∧
      0 < endPt.prevYd ∧
      (∀ e ∈ evList.take endPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (endPt.prevYn : ℝ) / endPt.prevYd) ∧
      (∀ t : ℝ, (startPt.prevYn : ℝ) / startPt.prevYd < t → t < (endPt.prevYn : ℝ) / endPt.prevYd →
        (∀ r ∈ dualsList, t ≠ (r.yn : ℝ) / r.yd) →
        ∃ rp : RowParams, RowValid tbl t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd) := by
  unfold checkG2Chunk at hchk
  rw [happly0] at hchk; dsimp only at hchk
  set rows := (dualsList.drop startPt.startIdx).take (endPt.startIdx - startPt.startIdx)
  set tinyC := tinyFList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
  set exC := exactCalls.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
  set spC := splitHintsList.dropWhile (fun t => Nat.blt t.1 startPt.startIdx)
  cases haux : checkG2ChunkAux startPt.startIdx rows st0 (evList.drop startPt.evIdx) startPt.evIdx
      startPt.prevYn startPt.prevYd tinyC exC spC with
  | none => rw [haux] at hchk; simp at hchk
  | some res =>
    rcases res with ⟨endIdx, stEnd, evIdxEnd, ynEnd, ydEnd⟩
    rw [haux] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨_, hevIdx⟩, hyn⟩, hyd⟩, hclsPQ⟩, hP, hQ⟩
    obtain ⟨extra, todoEnd, hevs_eq, hevIdx_eq, hydEnd, hinvEnd, hdoneEnd, hcover⟩ :=
      checkG2ChunkAux_sound hrows rows startPt.startIdx st0 (evList.take startPt.evIdx)
        (evList.drop startPt.evIdx) startPt.evIdx startPt.prevYn startPt.prevYd tinyC exC spC
        endIdx stEnd evIdxEnd ynEnd ydEnd hyd0 hinv0 hdone0 haux
    obtain ⟨htake, hdrop⟩ := list_take_drop_split evList extra todoEnd startPt.evIdx hevs_eq
    rw [← hevIdx_eq] at htake hdrop
    rw [htake, hdrop] at hinvEnd
    rw [htake] at hdoneEnd
    have hevIdx_le : evIdxEnd ≤ evList.length := by
      have hlen : extra.length + todoEnd.length = (evList.drop startPt.evIdx).length := by
        rw [← List.length_append, ← hevs_eq]
      rw [List.length_drop] at hlen
      omega
    subst hevIdx hyn hyd
    have happlyEnd : applyChunkPt endPt = some stEnd :=
      applyChunkPt_eq_of_extract stEnd endPt hinvEnd.1 hinvEnd.2.1 hclsPQ (Prod.ext hP hQ)
    refine ⟨stEnd, happlyEnd, hinvEnd, hevIdx_le, hydEnd, hdoneEnd, ?_⟩
    intro t ht_lo ht_hi hne
    exact hcover t ht_lo ht_hi (fun r hr => hne r (List.mem_of_mem_drop (List.mem_of_mem_take hr)))

/-- Interval coverage statement across `[startPt, endPt)` for composing sub-chunks. -/
def G2Span (E : Finset ℝ) (startPt endPt : ChunkPt) : Prop :=
  ∀ st0 : SweepState,
    applyChunkPt startPt = some st0 →
    SweepInv st0 (evList.take startPt.evIdx) (evList.drop startPt.evIdx) →
    startPt.evIdx ≤ evList.length →
    0 < startPt.prevYd →
    (∀ e ∈ evList.take startPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (startPt.prevYn : ℝ) / startPt.prevYd) →
    ∃ stEnd : SweepState,
      applyChunkPt endPt = some stEnd ∧
      SweepInv stEnd (evList.take endPt.evIdx) (evList.drop endPt.evIdx) ∧
      endPt.evIdx ≤ evList.length ∧
      0 < endPt.prevYd ∧
      (∀ e ∈ evList.take endPt.evIdx, (e.bpn : ℝ) / e.bpd ≤ (endPt.prevYn : ℝ) / endPt.prevYd) ∧
      (∀ t : ℝ, (startPt.prevYn : ℝ) / startPt.prevYd < t → t < (endPt.prevYn : ℝ) / endPt.prevYd →
        t ∉ E →
        ∃ rp : RowParams, RowValid tbl t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd)

theorem G2Span_of_chunkFast (hrows : checkAllRowsOK = true)
    (hevs : evList = evListData) (hinit : initSweepState = initSweepData)
    {E : Finset ℝ} (hduals : ∀ r ∈ dualsList, (r.yn : ℝ) / r.yd ∈ E)
    (startPt endPt : ChunkPt) (hchk : checkG2ChunkFast startPt endPt = true) :
    G2Span E startPt endPt := by
  intro st0 happly0 hinv0 hidx0 hyd0 hdone0
  have hchk' : checkG2Chunk startPt endPt = true := by
    rwa [← checkG2ChunkFast_eq hevs hinit startPt endPt]
  obtain ⟨stEnd, happlyEnd, hinvEnd, hidxEnd, hydEnd, hdoneEnd, hcov⟩ :=
    checkG2Chunk_sound hrows startPt endPt st0 happly0 hinv0 hidx0 hyd0 hdone0 hchk'
  refine ⟨stEnd, happlyEnd, hinvEnd, hidxEnd, hydEnd, hdoneEnd, fun t ht_lo ht_hi htE => ?_⟩
  exact hcov t ht_lo ht_hi (fun r hr heq => htE (heq ▸ hduals r hr))

theorem G2Span_trans {E : Finset ℝ} {a b c : ChunkPt}
    (hb : (b.prevYn : ℝ) / b.prevYd ∈ E)
    (hab : G2Span E a b) (hbc : G2Span E b c) : G2Span E a c := by
  intro st0 happly0 hinv0 hidx0 hyd0 hdone0
  obtain ⟨st1, happly1, hinv1, hidx1, hyd1, hdone1, hcov1⟩ :=
    hab st0 happly0 hinv0 hidx0 hyd0 hdone0
  obtain ⟨st2, happly2, hinv2, hidx2, hyd2, hdone2, hcov2⟩ :=
    hbc st1 happly1 hinv1 hidx1 hyd1 hdone1
  refine ⟨st2, happly2, hinv2, hidx2, hyd2, hdone2, fun t ht_lo ht_hi htE => ?_⟩
  have hne : t ≠ (b.prevYn : ℝ) / b.prevYd := fun h => htE (h ▸ hb)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcov1 t ht_lo hlt htE
  · exact hcov2 t hgt ht_hi htE

private theorem list_take_add {α : Type*} : ∀ (l : List α) (a b : Nat),
    l.take (a + b) = l.take a ++ (l.drop a).take b
  | l, 0, b => by simp
  | [], a + 1, b => by simp [Nat.succ_add]
  | x :: xs, a + 1, b => by
    simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_take_add xs a b)

/-- Slice-level interval coverage inside one base checkpoint, indexed by row offsets `[off1, off2)`. -/
def G2SliceSpan (E : Finset ℝ) (basePt : ChunkPt) (off1 off2 : Nat) : Prop :=
  ∀ st0 st1 todo1 ei1 yn1 yd1,
    applyChunkPt basePt = some st0 →
    skipRows ((dualsList.drop basePt.startIdx).take off1) st0 (evList.drop basePt.evIdx)
      basePt.evIdx basePt.prevYn basePt.prevYd = some (st1, todo1, ei1, yn1, yd1) →
    todo1 = evList.drop ei1 →
    SweepInv st1 (evList.take ei1) (evList.drop ei1) →
    ei1 ≤ evList.length →
    0 < yd1 →
    (∀ e ∈ evList.take ei1, (e.bpn : ℝ) / e.bpd ≤ (yn1 : ℝ) / yd1) →
    ∃ st2 todo2 ei2 yn2 yd2,
      skipRows ((dualsList.drop basePt.startIdx).take off2) st0 (evList.drop basePt.evIdx)
        basePt.evIdx basePt.prevYn basePt.prevYd = some (st2, todo2, ei2, yn2, yd2) ∧
      todo2 = evList.drop ei2 ∧
      SweepInv st2 (evList.take ei2) (evList.drop ei2) ∧
      ei2 ≤ evList.length ∧
      0 < yd2 ∧
      (∀ e ∈ evList.take ei2, (e.bpn : ℝ) / e.bpd ≤ (yn2 : ℝ) / yd2) ∧
      (∀ t : ℝ, (yn1 : ℝ) / yd1 < t → t < (yn2 : ℝ) / yd2 → t ∉ E →
        ∃ rp : RowParams, RowValid tbl t rp ∧
          ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd)

theorem G2SliceSpan_of_slice (hrows : checkAllRowsOK = true)
    (hevs : evList = evListData) (hinit : initSweepState = initSweepData)
    {E : Finset ℝ} (hduals : ∀ r ∈ dualsList, (r.yn : ℝ) / r.yd ∈ E)
    (basePt : ChunkPt) (off count : Nat) (hchk : checkG2Slice basePt off count = true) :
    G2SliceSpan E basePt off (off + count) := by
  intro st0 st1 todo1 ei1 yn1 yd1 happly0 hskip1 htodo1 hinv1 _hidx1 hyd1 hdone1
  unfold checkG2Slice at hchk
  rw [applyChunkPtFast_eq hinit, happly0] at hchk; dsimp only at hchk
  rw [← hevs, hskip1] at hchk; dsimp only at hchk
  set rows := (dualsList.drop (basePt.startIdx + off)).take count
  set tinyC := tinyFList.dropWhile (fun t => Nat.blt t.1 (basePt.startIdx + off))
  set exC := exactCalls.dropWhile (fun t => Nat.blt t.1 (basePt.startIdx + off))
  set spC := splitHintsList.dropWhile (fun t => Nat.blt t.1 (basePt.startIdx + off))
  cases haux : checkG2ChunkAux (basePt.startIdx + off) rows st1 todo1 ei1 yn1 yd1 tinyC exC spC with
  | none => rw [haux] at hchk; simp at hchk
  | some res =>
    rcases res with ⟨endIdx, st2, ei2, yn2, yd2⟩
    obtain ⟨todo2', hskip_rows, _⟩ :=
      checkG2ChunkAux_eq_skipRows (basePt.startIdx + off) rows st1 todo1 ei1 yn1 yd1
        tinyC exC spC endIdx st2 ei2 yn2 yd2 haux
    have htodo2 : todo2' = evList.drop ei2 :=
      skipRows_drop evList rows st1 ei1 yn1 yd1 st2 todo2' ei2 yn2 yd2 (htodo1 ▸ hskip_rows)
    have hskip2 :
        skipRows ((dualsList.drop basePt.startIdx).take (off + count)) st0 (evList.drop basePt.evIdx)
          basePt.evIdx basePt.prevYn basePt.prevYd = some (st2, todo2', ei2, yn2, yd2) := by
      rw [list_take_add, List.drop_drop]
      rw [skipRows_append, hskip1]
      dsimp only [Option.bind]
      exact hskip_rows
    rw [htodo1] at haux
    obtain ⟨extra, todoEnd, hevs_eq, hevIdx_eq, hyd2, hinv2, hdone2, hcov⟩ :=
      checkG2ChunkAux_sound hrows rows (basePt.startIdx + off) st1 (evList.take ei1) (evList.drop ei1)
        ei1 yn1 yd1 tinyC exC spC endIdx st2 ei2 yn2 yd2 hyd1 hinv1 hdone1 haux
    obtain ⟨htake, hdrop⟩ := list_take_drop_split evList extra todoEnd ei1 hevs_eq
    rw [← hevIdx_eq] at htake hdrop
    rw [htake, hdrop] at hinv2
    rw [htake] at hdone2
    have hei2_le : ei2 ≤ evList.length := by
      have hlen : extra.length + todoEnd.length = (evList.drop ei1).length := by
        rw [← List.length_append, ← hevs_eq]
      rw [List.length_drop] at hlen
      omega
    refine ⟨st2, todo2', ei2, yn2, yd2, hskip2, htodo2, hinv2, hei2_le, hyd2, hdone2, fun t ht_lo ht_hi htE => ?_⟩
    exact hcov t ht_lo ht_hi (fun r hr heq => htE (heq ▸ hduals r (List.mem_of_mem_drop (List.mem_of_mem_take hr))))

theorem G2SliceSpan_trans {E : Finset ℝ} {basePt : ChunkPt} {a b c : Nat}
    (hb : 0 < b) (hduals : ∀ r ∈ dualsList, (r.yn : ℝ) / r.yd ∈ E)
    (hab : G2SliceSpan E basePt a b) (hbc : G2SliceSpan E basePt b c) :
    G2SliceSpan E basePt a c := by
  intro st0 st1 todo1 ei1 yn1 yd1 happly0 hskip1 htodo1 hinv1 hidx1 hyd1 hdone1
  obtain ⟨st_b, todo_b, ei_b, yn_b, yd_b, hskip_b, htodo_b, hinv_b, hidx_b, hyd_b, hdone_b, hcov1⟩ :=
    hab st0 st1 todo1 ei1 yn1 yd1 happly0 hskip1 htodo1 hinv1 hidx1 hyd1 hdone1
  obtain ⟨st2, todo2, ei2, yn2, yd2, hskip2, htodo2, hinv2, hidx2, hyd2, hdone2, hcov2⟩ :=
    hbc st0 st_b todo_b ei_b yn_b yd_b happly0 hskip_b htodo_b hinv_b hidx_b hyd_b hdone_b
  refine ⟨st2, todo2, ei2, yn2, yd2, hskip2, htodo2, hinv2, hidx2, hyd2, hdone2, fun t ht_lo ht_hi htE => ?_⟩
  cases htake : (dualsList.drop basePt.startIdx).take b with
  | nil =>
    have hnil : dualsList.drop basePt.startIdx = [] := by
      cases hdr : dualsList.drop basePt.startIdx with
      | nil => rfl
      | cons x xs =>
        rw [hdr] at htake
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb) with ⟨b', rfl⟩
        simp at htake
    have hskip_b' := hskip_b
    have hskip2' := hskip2
    rw [htake] at hskip_b'
    rw [hnil, List.take_nil] at hskip2'
    simp only [skipRows, Option.some.injEq, Prod.mk.injEq] at hskip_b' hskip2'
    rcases hskip_b' with ⟨_, _, _, hyn_b, hyd_b'⟩
    rcases hskip2' with ⟨_, _, _, hyn2, hyd2'⟩
    subst hyn_b hyd_b' hyn2 hyd2'
    exact hcov1 t ht_lo ht_hi htE
  | cons r0 rs =>
    have hskip_b' := hskip_b
    rw [htake] at hskip_b'
    obtain ⟨r, hmem, hyn_r, hyd_r⟩ :=
      skipRows_last_mem (r0 :: rs) (List.cons_ne_nil _ _) st0 (evList.drop basePt.evIdx)
        basePt.evIdx basePt.prevYn basePt.prevYd st_b todo_b ei_b yn_b yd_b hskip_b'
    have hr_duals : r ∈ dualsList :=
      List.mem_of_mem_drop (List.mem_of_mem_take (htake ▸ hmem))
    have hmemE : (yn_b : ℝ) / yd_b ∈ E := by rw [hyn_r, hyd_r]; exact hduals r hr_duals
    have hne : t ≠ (yn_b : ℝ) / yd_b := fun h => htE (h ▸ hmemE)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcov1 t ht_lo hlt htE
    · exact hcov2 t hgt ht_hi htE

theorem G2Span_of_slices (hevs : evList = evListData) (hinit : initSweepState = initSweepData)
    {E : Finset ℝ} (basePt endPt : ChunkPt)
    (hspan : G2SliceSpan E basePt 0 (endPt.startIdx - basePt.startIdx))
    (hend : checkG2EndPt basePt endPt = true) :
    G2Span E basePt endPt := by
  intro st0 happly0 hinv0 hidx0 hyd0 hdone0
  obtain ⟨stEnd, todoEnd, eiEnd, ynEnd, ydEnd, hskipEnd, _, hinvEnd, heiEnd_le, hydEnd, hdoneEnd, hcov⟩ :=
    hspan st0 st0 (evList.drop basePt.evIdx) basePt.evIdx basePt.prevYn basePt.prevYd
      happly0 rfl rfl hinv0 hidx0 hyd0 hdone0
  unfold checkG2EndPt at hend
  rw [applyChunkPtFast_eq hinit, happly0] at hend; dsimp only at hend
  rw [← hevs, hskipEnd] at hend; dsimp only at hend
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hend
  rcases hend with ⟨⟨⟨⟨⟨_, hevIdx⟩, hyn⟩, hyd⟩, hclsPQ⟩, hP, hQ⟩
  subst hevIdx hyn hyd
  have happlyEnd : applyChunkPt endPt = some stEnd :=
    applyChunkPt_eq_of_extract stEnd endPt hinvEnd.1 hinvEnd.2.1 hclsPQ (Prod.ext hP hQ)
  exact ⟨stEnd, happlyEnd, hinvEnd, heiEnd_le, hydEnd, hdoneEnd, hcov⟩

end C94.Cert
