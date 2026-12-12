-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceMeta

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

lemma mkVolEv_j (j : Nat) (vol : Nat × Nat) (s : Nat) : (mkVolEv j vol s).j = j := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

lemma mkVolEv_s (j : Nat) (vol : Nat × Nat) (s : Nat) : (mkVolEv j vol s).s = s := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

lemma mkVolEv_isSub (j : Nat) (vol : Nat × Nat) (s : Nat) :
    (mkVolEv j vol s).isSub = !(Nat.blt vol.2 (2 * vol.1)) := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

lemma mkVolEv_bp (j : Nat) (vol : Nat × Nat) (s : Nat) :
    (mkVolEv j vol s).bpn = (if Nat.blt vol.2 (2 * vol.1) then vol.2 - vol.1 else vol.1) ∧
    (mkVolEv j vol s).bpd = vol.2 := by
  unfold mkVolEv; cases Nat.blt vol.2 (2 * vol.1) <;> simp

def rowVol (j : Nat) (bp : Nat × Nat) (e : Nat × Nat × Nat × Nat) : Nat × Nat :=
  if Nat.beq j 984 then resL.getD (e.1 - 1) (0, 1) else (e.1 * bp.1, bp.2)

lemma rowEvsAux_perm (j : Nat) (bp : Nat × Nat) : ∀ idx items acc,
    ((rowEvsAux j bp idx items acc).map (·.1)).Perm
      (items.map (fun e => mkVolEv j (rowVol j bp e) e.2.2.2) ++ acc.map (·.1))
  | _, [], _ => by simp [rowEvsAux]
  | idx, e :: rest, acc => by
    have ih := rowEvsAux_perm j bp (idx + 1) rest
      ((mkVolEv j (rowVol j bp e) e.2.2.2, j, idx) :: acc)
    unfold rowEvsAux; dsimp +zetaHave only
    unfold rowVol at ih ⊢
    cases hj : Nat.beq j 984
    · simp only [hj, Bool.false_eq_true, ↓reduceIte, List.map_cons] at ih ⊢
      exact ih.trans List.perm_middle
    · simp only [hj, ↓reduceIte, List.map_cons] at ih ⊢
      exact ih.trans List.perm_middle

lemma canonEvsAux_perm : ∀ (bRest : List (Nat × Nat)) (bPrev : Nat × Nat) (j0 : Nat)
    (pRest : List (Nat × Nat × List (Nat × Nat × Nat × Nat))) (evAcc : List (EvItem × Nat × Nat)),
    checkAllRowsAux bPrev j0 pRest bRest = true →
    2 ≤ j0 → j0 + bRest.length = 984 →
    bPrev = bL.getD (j0 - 1) (0, 1) →
    (∀ r, r < bRest.length → bRest.getD r (0, 1) = bL.getD (j0 + r) (0, 1)) →
    ((canonEvsAux bPrev evAcc pRest bRest).map (·.1)).Perm
      (evAcc.map (·.1) ++ pRest.flatMap (fun r =>
        r.2.2.map (fun e => mkVolEv r.1 (rowVol r.1 (bL.getD (r.1 - 1) (0, 1)) e) e.2.2.2)))
  | [], bPrev, j0, pRest, evAcc, haux, _hj0, hlen, _hbPrev, _hbGet => by
    have hj904 : j0 = 984 := by simp at hlen; omega
    subst hj904
    rcases pRest with _ | ⟨⟨jg, D, items⟩, _ | _⟩
    · simp [checkAllRowsAux] at haux
    · simp only [checkAllRowsAux, Bool.and_eq_true, Nat.beq_eq] at haux
      have hjg : jg = 984 := haux.1.1.1
      subst hjg
      simp only [canonEvsAux, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (rowEvsAux_perm 984 (0, 1) 0 items evAcc).trans List.perm_append_comm
    · simp [checkAllRowsAux] at haux
  | bCurr :: bRest, bPrev, j0, pRest, evAcc, haux, hj0, hlen, hbPrev, hbGet => by
    have hj903 : j0 ≤ 983 := by simp at hlen; omega
    rcases pRest with _ | ⟨⟨jg, D, items⟩, pRest'⟩
    · simp [checkAllRowsAux] at haux
    · rw [checkAllRowsAux.eq_2, Bool.and_eq_true] at haux
      rcases haux with ⟨hcur, hnext⟩
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcur
      have hjg : j0 = jg := hcur.1.1.1.1.1
      subst hjg
      have ih := canonEvsAux_perm bRest bCurr (j0 + 1) pRest'
        (rowEvsAux j0 bPrev 0 items evAcc) hnext (by omega)
        (by simp only [List.length_cons] at hlen; omega)
        (by have h := hbGet 0 (by simp); simpa using h)
        (fun r hr => by
          have h := hbGet (r + 1) (by simp [hr])
          simp only [List.getD_cons_succ] at h
          rw [h, show j0 + (r + 1) = j0 + 1 + r by omega])
      simp only [canonEvsAux]
      refine ih.trans ?_
      have hrp : ((rowEvsAux j0 bPrev 0 items evAcc).map (·.1)).Perm
          (evAcc.map (·.1) ++ items.map (fun e => mkVolEv j0 (rowVol j0 (bL.getD (j0 - 1) (0, 1)) e) e.2.2.2)) := by
        rw [← hbPrev]
        exact (rowEvsAux_perm j0 bPrev 0 items evAcc).trans List.perm_append_comm
      simpa [List.flatMap_cons, List.append_assoc] using hrp.append_right _

end C94.Cert
