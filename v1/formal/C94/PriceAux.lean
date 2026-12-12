-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceKnapsack

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset

/-! ## Section 3: Table validation, Blocked SweepInv & PQ Charge Representation -/

lemma nat_beq_true {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl _

lemma nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma foldl_add_nat {α : Type*} (f : α → Nat) :
    ∀ (l : List α) (s : Nat), l.foldl (fun acc e => acc + f e) s = s + (l.map f).sum
  | [], _ => by simp
  | e :: l, s => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_nat f l]
    omega

lemma foldl_pq_step (bp : Nat × Nat) : ∀ (items : List (Nat × Nat × Nat × Nat)) (p qv : Nat),
    items.foldl (fun (pq : Nat × Nat) e =>
      let vn := e.1 * bp.1
      match Nat.blt bp.2 (2 * vn) with
      | true => (pq.1, pq.2 + e.2.2.2)
      | false => (pq.1 + e.2.2.2, pq.2 + e.2.2.2)) (p, qv) =
    (p + (items.map (fun e => if Nat.blt bp.2 (2 * (e.1 * bp.1)) then 0 else e.2.2.2)).sum,
     qv + (items.map (·.2.2.2)).sum)
  | [], _, _ => by simp
  | e :: items, p, qv => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases h : Nat.blt bp.2 (2 * (e.1 * bp.1))
    · simp only [foldl_pq_step bp items]
      ext <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [foldl_pq_step bp items]
      ext <;> simp only [↓reduceIte] <;> omega

lemma foldl_pq_tiny : ∀ (items : List (Nat × Nat × Nat × Nat)) (p qv : Nat),
    items.foldl (fun (pq : Nat × Nat) e =>
      let vr := resL.getD (e.1 - 1) (0, 1)
      match Nat.blt vr.2 (2 * vr.1) with
      | true => (pq.1, pq.2 + e.2.2.2)
      | false => (pq.1 + e.2.2.2, pq.2 + e.2.2.2)) (p, qv) =
    (p + (items.map (fun e =>
        let vr := resL.getD (e.1 - 1) (0, 1)
        if Nat.blt vr.2 (2 * vr.1) then 0 else e.2.2.2)).sum,
     qv + (items.map (·.2.2.2)).sum)
  | [], _, _ => by simp
  | e :: items, p, qv => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases h : Nat.blt (resL.getD (e.1 - 1) (0, 1)).2 (2 * (resL.getD (e.1 - 1) (0, 1)).1)
    · rw [foldl_pq_tiny items]
      ext <;> simp <;> omega
    · rw [foldl_pq_tiny items]
      ext <;> simp; omega

lemma foldl_pq_gen {α : Type*} (pred : α → Bool) (w : α → Nat)
    (step : Nat × Nat → α → Nat × Nat)
    (hstep : ∀ pq e, step pq e = if pred e then (pq.1, pq.2 + w e) else (pq.1 + w e, pq.2 + w e)) :
    ∀ (items : List α) (p qv : Nat),
      items.foldl step (p, qv) =
        (p + (items.map (fun e => if pred e then 0 else w e)).sum,
         qv + (items.map w).sum)
  | [], _, _ => by simp
  | e :: items, p, qv => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, hstep (p, qv) e]
    cases h : pred e
    · simp only [Bool.false_eq_true, ↓reduceIte, foldl_pq_gen pred w step hstep items]
      ext <;> simp <;> omega
    · simp only [↓reduceIte, foldl_pq_gen pred w step hstep items]
      ext <;> simp; omega

lemma checkAllRowsAux_spec : ∀ (bRest : List (Nat × Nat)) (bPrev : Nat × Nat) (j0 : Nat)
    (pRest : List (Nat × Nat × List (Nat × Nat × Nat × Nat))),
    checkAllRowsAux bPrev j0 pRest bRest = true →
    2 ≤ j0 → j0 + bRest.length = 984 →
    bPrev = bL.getD (j0 - 1) (0, 1) →
    (∀ r, r < bRest.length → bRest.getD r (0, 1) = bL.getD (j0 + r) (0, 1)) →
    pRest.map (·.1) = List.range' j0 (985 - j0) ∧
    (∀ j D items, (j, D, items) ∈ pRest →
      rowOK (D, items) = true ∧ items ≠ [] ∧
      (j = 984 → ∀ e ∈ items, 1 ≤ e.1 ∧ e.1 ≤ resL.length) ∧
      (j ≤ 983 → 2 ≤ j ∧
        (∀ e ∈ items, 0 < e.1 ∧ e.1 * (bL.getD (j - 1) (0, 1)).1 ≤ (bL.getD (j - 1) (0, 1)).2) ∧
        (j ≤ 342 → (∀ e ∈ items, e.1 = 1 ∨ e.1 = 2) ∧ (∃ e ∈ items, e.1 = 2))))
  | [], bPrev, j0, pRest, haux, hj0, hlen, hbPrev, _hbGet => by
    have hj904 : j0 = 984 := by simp at hlen; omega
    subst hj904
    rcases pRest with _ | ⟨⟨jg, D, items⟩, _ | _⟩
    · simp [checkAllRowsAux] at haux
    · simp only [checkAllRowsAux, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, List.all_eq_true, Nat.ble_eq] at haux
      rcases haux with ⟨⟨⟨hjg, hrok⟩, hne⟩, hall⟩
      subst hjg
      refine ⟨by simp, fun j D' items' hm => ?_⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩
      exact ⟨hrok, hne, fun _ => hall, fun hle => by omega⟩
    · simp [checkAllRowsAux] at haux
  | bCurr :: bRest, bPrev, j0, pRest, haux, hj0, hlen, hbPrev, hbGet => by
    have hj903 : j0 ≤ 983 := by simp at hlen; omega
    rcases pRest with _ | ⟨⟨jg, D, items⟩, pRest'⟩
    · simp [checkAllRowsAux] at haux
    · rw [checkAllRowsAux.eq_2, Bool.and_eq_true] at haux
      rcases haux with ⟨hcur, hnext⟩
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcur
      rcases hcur with ⟨⟨⟨⟨⟨hjg, _⟩, hrok⟩, hne⟩, heitems⟩, hlarge⟩
      subst hjg
      have ih := checkAllRowsAux_spec bRest bCurr (j0 + 1) pRest' hnext (by omega)
        (by simp only [List.length_cons] at hlen; omega)
        (by have h := hbGet 0 (by simp); simpa using h)
        (fun r hr => by
          have h := hbGet (r + 1) (by simp [hr])
          simp only [List.getD_cons_succ] at h
          rw [h, show j0 + (r + 1) = j0 + 1 + r by omega])
      refine ⟨?_, ?_⟩
      · have hr : 985 - j0 = (985 - (j0 + 1)) + 1 := by omega
        rw [hr, List.range']
        simp only [List.map_cons, ih.1]
      · intro j D' items' hm
        rcases List.mem_cons.1 hm with h0 | htail
        · simp only [Prod.mk.injEq] at h0
          rcases h0 with ⟨rfl, rfl, rfl⟩
          refine ⟨hrok, hne, fun h => absurd h (by omega), fun _ => ⟨hj0, ?_, ?_⟩⟩
          · intro e he
            have hei := heitems e he
            rw [← hbPrev]
            exact ⟨Nat.ble_eq.mp hei.1, hei.2⟩
          · intro h342
            have hb342 : Nat.ble j 342 = true := Nat.ble_eq.mpr h342
            rw [hb342] at hlarge
            simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
              Bool.or_eq_true, Nat.beq_eq] at hlarge
            exact ⟨hlarge.1, hlarge.2⟩
        · exact ih.2 j D' items' htail

lemma find_eq_of_mem_nodup {α : Type*} (k : α → Nat) (l : List α) (x : α)
    (hx : x ∈ l) (hnd : (l.map k).Nodup) :
    l.find? (fun y => decide (k y = k x)) = some x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 hx with rfl | hx'
    · simp
    · have hne : k a ≠ k x := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx')
      simp [hne, ih hx' hnd.2]

structure AllRowsInfo where
  bLen : bL.length = 984
  bAnti : antiB bL = true
  bPos : ∀ p ∈ bL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2
  resLen : resL.length = 73
  resPos : ∀ p ∈ resL, 0 < p.2 ∧ 0 < p.1 ∧ p.1 ≤ p.2
  propKeys : propL.map (·.1) = List.range' 2 983
  rowOKAll : ∀ j, 2 ≤ j → j ≤ 984 → rowOK (classRow j) = true ∧ (classRow j).2 ≠ []
  smallPos : ∀ j, 2 ≤ j → j ≤ 983 → ∀ e ∈ (classRow j).2,
    0 < e.1 ∧ e.1 * (bL.getD (j - 1) (0, 1)).1 ≤ (bL.getD (j - 1) (0, 1)).2
  largeSub : ∀ j, 2 ≤ j → j ≤ 342 →
    (∀ e ∈ (classRow j).2, e.1 = 1 ∨ e.1 = 2) ∧ (∃ e ∈ (classRow j).2, e.1 = 2)
  tinyRes : ∀ e ∈ (classRow 984).2, 1 ≤ e.1 ∧ e.1 ≤ resL.length


end C94.Cert
