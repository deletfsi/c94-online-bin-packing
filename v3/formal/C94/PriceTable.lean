-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceEvents

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

lemma evSum_eq_filter (j : Nat) (isSub : Bool) : ∀ l : List EvItem,
    evSum j isSub l = evSum j isSub (l.filter (fun ev => Nat.beq ev.j j))
  | [] => rfl
  | ev :: l => by
    by_cases hj : ev.j = j
    · have hb : Nat.beq ev.j j = true := nat_beq_true hj
      simp [evSum, hb, evSum_eq_filter j isSub l]
    · have hb : Nat.beq ev.j j = false := nat_beq_false hj
      simp [evSum, hb, evSum_eq_filter j isSub l]

lemma items_evSum (j : Nat) (bp : Nat × Nat) (isSub : Bool) : ∀ items : List (Nat × Nat × Nat × Nat),
    evSum j isSub (items.map (fun e => mkVolEv j (rowVol j bp e) e.2.2.2)) =
      (items.map (fun e =>
        let vol := rowVol j bp e
        if Bool.beq (!Nat.blt vol.2 (2 * vol.1)) isSub then e.2.2.2 else 0)).sum
  | [] => rfl
  | e :: items => by
    rw [List.map_cons, evSum, List.map_cons, List.sum_cons, items_evSum j bp isSub items]
    simp [mkVolEv_j, mkVolEv_s, mkVolEv_isSub]

lemma range_desc_pairwise : ∀ s n : Nat,
    ((List.range' s n).reverse).Pairwise (· > ·)
  | s, 0 => by simp
  | s, n + 1 => by
    rw [List.range', List.reverse_cons, List.pairwise_append]
    refine ⟨range_desc_pairwise (s + 1) n, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
    simp only [List.mem_reverse, List.mem_range'_1] at ha
    simp only [List.mem_singleton] at hb
    subst hb; omega

lemma sum_le_mul_sum : ∀ l : List (Nat × Nat × Nat × Nat),
    (∀ e ∈ l, 0 < e.1) → (l.map (·.2.2.2)).sum ≤ (l.map (fun e => e.1 * e.2.2.2)).sum
  | [], _ => le_rfl
  | e :: l, h => by
    have he := Nat.one_mul e.2.2.2 ▸ Nat.mul_le_mul_right e.2.2.2 (h e (by simp))
    have ih := sum_le_mul_sum l (fun e' he' => h e' (by simp [he']))
    simp only [List.map_cons, List.sum_cons]
    omega

lemma range'_add_one (s n : Nat) : List.range' s (n + 1) = List.range' s n ++ [s + n] := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    conv_lhs => rw [List.range', ih (s + 1)]
    conv_rhs => rw [List.range']
    rw [List.cons_append, Nat.add_assoc, Nat.add_comm 1 n]

lemma initSweepAux_spec : ∀ (bRest : List (Nat × Nat)) (bPrev : Nat × Nat) (j0 : Nat)
    (pRest : List (Nat × Nat × List (Nat × Nat × Nat × Nat))) (acc : List ClassSt),
    checkAllRowsAux bPrev j0 pRest bRest = true →
    2 ≤ j0 → j0 + bRest.length = 984 →
    bPrev = bL.getD (j0 - 1) (0, 1) →
    (∀ r, r < bRest.length → bRest.getD r (0, 1) = bL.getD (j0 + r) (0, 1)) →
    (∀ j D items, (j, D, items) ∈ pRest → classRow j = (D, items)) →
    (acc.map (·.j)) = (List.range' 2 (j0 - 2)).reverse →
    (∀ c ∈ acc, initClassValid c ∧
      c.P = (let items := (classRow c.j).2; let bp := bL.getD (c.j - 1) (0, 1)
        (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
      c.Q = ((classRow c.j).2.map (·.2.2.2)).sum) →
    ((flatCls (initSweepAux bPrev acc pRest bRest).blocks).map (·.j)) = (List.range' 2 982).reverse ∧
    BlocksSplitInv (initSweepAux bPrev acc pRest bRest).blocks ∧
    (∀ c ∈ flatCls (initSweepAux bPrev acc pRest bRest).blocks, initClassValid c ∧
      c.P = (let items := (classRow c.j).2; let bp := bL.getD (c.j - 1) (0, 1)
        (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
      c.Q = ((classRow c.j).2.map (·.2.2.2)).sum) ∧
    initTinyValid (initSweepAux bPrev acc pRest bRest).tiny ∧
    (initSweepAux bPrev acc pRest bRest).tiny.P =
      ((classRow 984).2.map (fun e =>
        let vr := resL.getD (e.1 - 1) (0, 1)
        if Nat.blt vr.2 (2 * vr.1) then 0 else e.2.2.2)).sum ∧
    (initSweepAux bPrev acc pRest bRest).tiny.Q = ((classRow 984).2.map (·.2.2.2)).sum
  | [], bPrev, j0, pRest, acc, haux, _hj0, hlen, _hbPrev, _hbGet, hrowFind, haccKeys, haccVal => by
    have hj904 : j0 = 984 := by simp at hlen; omega
    subst hj904
    rcases pRest with _ | ⟨⟨jg, D, items⟩, _ | _⟩
    · simp [checkAllRowsAux] at haux
    · simp only [checkAllRowsAux, Bool.and_eq_true, Nat.beq_eq] at haux
      have hjg : jg = 984 := haux.1.1.1
      subst hjg
      have hrok := haux.1.1.2
      obtain ⟨hD, -, -, -⟩ := rowOK_parts hrok
      have hcr := hrowFind 984 D items (by simp)
      simp only [initSweepAux]
      have hflat : flatCls (splitBlocksAux 30 [] acc) = acc := by
        rw [splitBlocksAux_flatMap]; simp
      have hkeys : ((flatCls (splitBlocksAux 30 [] acc)).map (·.j)) = (List.range' 2 982).reverse := by
        rw [hflat]; exact haccKeys
      have hsplit : BlocksSplitInv (splitBlocksAux 30 [] acc) := by
        refine splitBlocksAux_splitInv 30 [] acc (fun _ h => by simp at h) trivial ?_
        simpa [haccKeys] using range_desc_pairwise 2 982
      have hpq : (mkTinySt D items).P =
            ((classRow 984).2.map (fun e =>
              let vr := resL.getD (e.1 - 1) (0, 1)
              if Nat.blt vr.2 (2 * vr.1) then 0 else e.2.2.2)).sum ∧
          (mkTinySt D items).Q = ((classRow 984).2.map (·.2.2.2)).sum := by
        unfold mkTinySt; dsimp +zetaHave only
        rw [foldl_pq_gen (fun e => let vr := resL.getD (e.1 - 1) (0, 1); Nat.blt vr.2 (2 * vr.1))
          (·.2.2.2) _ (fun pq e => by dsimp +zetaHave only; cases Nat.blt _ _ <;> simp) items 0 0, hcr]
        simp
      refine ⟨hkeys, hsplit, ?_, ?_, hpq.1, hpq.2⟩
      · rw [hflat]; exact haccVal
      · exact ⟨rfl, by rw [hcr]; rfl, hD⟩
    · simp [checkAllRowsAux] at haux
  | bCurr :: bRest, bPrev, j0, pRest, acc, haux, hj0, hlen, hbPrev, hbGet, hrowFind, haccKeys, haccVal => by
    have hj903 : j0 ≤ 983 := by simp at hlen; omega
    rcases pRest with _ | ⟨⟨jg, D, items⟩, pRest'⟩
    · simp [checkAllRowsAux] at haux
    · rw [checkAllRowsAux.eq_2, Bool.and_eq_true] at haux
      rcases haux with ⟨hcur, hnext⟩
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcur
      rcases hcur with ⟨⟨⟨⟨⟨hjg, _⟩, hrok⟩, hne⟩, heitems⟩, hlarge⟩
      subst hjg
      have hcr := hrowFind j0 D items (by simp)
      obtain ⟨hD, _hnd, hsumD, _hall⟩ := rowOK_parts hrok
      set cNew := mkClassSt j0 bCurr bPrev D items
      have hcNew_j : cNew.j = j0 := rfl
      have hcNew_valid : initClassValid cNew := by
        refine ⟨hj0, hj903, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h := hbGet 0 (by simp); simpa [cNew, mkClassSt] using h
        · rw [hcNew_j, ← hbPrev]; rfl
        · dsimp only [cNew, mkClassSt]; rw [hcr]
        · dsimp only [cNew, mkClassSt]
          rw [foldl_add_nat]
          have hpos_sum : (items.map (·.2.2.2)).sum ≤ (items.map (fun e => e.1 * e.2.2.2)).sum :=
            sum_le_mul_sum items (fun e he => Nat.ble_eq.mp (heitems e he).1)
          omega
        · intro h342
          have hb342 : Nat.ble j0 342 = true := Nat.ble_eq.mpr (by rw [hcNew_j] at h342; exact h342)
          dsimp only [cNew, mkClassSt]
          rw [hb342, hcr]; dsimp only
          exact ⟨rfl, rfl, hD, by rw [← hsumD]; exact dNum_le_sum items⟩
        · intro hgt
          have hb342 : Nat.ble j0 342 = false := by
            cases hb : Nat.ble j0 342
            · rfl
            · have := Nat.ble_eq.mp hb; rw [hcNew_j] at hgt; omega
          dsimp only [cNew, mkClassSt]
          simp [hb342]
      have haccKeys' : ((cNew :: acc).map (·.j)) = (List.range' 2 (j0 + 1 - 2)).reverse := by
        rw [List.map_cons, hcNew_j, haccKeys]
        have heq : j0 + 1 - 2 = (j0 - 2) + 1 := by omega
        rw [heq, range'_add_one, List.reverse_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        have : 2 + (j0 - 2) = j0 := by omega
        rw [this]
      have hcNew_pq :
          cNew.P = (let items' := (classRow cNew.j).2; let bp := bL.getD (cNew.j - 1) (0, 1)
            (items'.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
          cNew.Q = ((classRow cNew.j).2.map (·.2.2.2)).sum := by
        rw [hcNew_j, hcr, ← hbPrev]
        dsimp +zetaHave only [cNew, mkClassSt]
        rw [foldl_pq_gen (fun e => Nat.blt bPrev.2 (2 * (e.1 * bPrev.1)))
          (·.2.2.2) _ (fun pq e => by cases Nat.blt _ _ <;> simp) items 0 0]
        simp
      have haccVal' : ∀ c ∈ cNew :: acc, initClassValid c ∧
          c.P = (let items := (classRow c.j).2; let bp := bL.getD (c.j - 1) (0, 1)
            (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum) ∧
          c.Q = ((classRow c.j).2.map (·.2.2.2)).sum := by
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc'
        · exact ⟨hcNew_valid, hcNew_pq⟩
        · exact haccVal c hc'
      have ih := initSweepAux_spec bRest bCurr (j0 + 1) pRest' (cNew :: acc) hnext (by omega)
        (by simp only [List.length_cons] at hlen; omega)
        (by have h := hbGet 0 (by simp); simpa using h)
        (fun r hr => by
          have h := hbGet (r + 1) (by simp [hr])
          simp only [List.getD_cons_succ] at h
          rw [h, show j0 + (r + 1) = j0 + 1 + r by omega])
        (fun j D' items' hm => hrowFind j D' items' (by simp [hm]))
        haccKeys' haccVal'
      simpa [initSweepAux] using ih

end C94.Cert
