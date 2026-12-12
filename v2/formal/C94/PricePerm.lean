-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PriceCanon

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

lemma exposeBounds (hinfo : AllRowsInfo) :
    ∃ p q r, bL = p :: q :: r := by
  have h := hinfo.bLen
  generalize bL = l at *
  rcases l with _ | ⟨p, _ | ⟨q, r⟩⟩
  · simp at h
  · simp at h
  · exact ⟨p, q, r, rfl⟩

private lemma transferPerm (e l : List (EvItem × Nat × Nat)) (r : List EvItem)
    (h : e = l.reverse) (a : (l.map (·.1)).Perm ([].map (fun x : EvItem × Nat × Nat => x.1) ++ r)) :
    (e.map (·.1)).Perm r := by
  subst e
  exact (List.Perm.map (fun x : EvItem × Nat × Nat => x.1) (List.reverse_perm l)).trans a

lemma canonEvs_perm (hinfo : AllRowsInfo) (hrows : checkAllRowsOK = true) :
    (canonEvs.map (·.1)).Perm
      (propL.flatMap (fun r =>
        r.2.2.map (fun e => mkVolEv r.1 (rowVol r.1 (bL.getD (r.1 - 1) (0, 1)) e) e.2.2.2))) := by
  have h := hrows
  unfold checkAllRowsOK at h
  simp only [Bool.and_eq_true] at h
  have haux := h.2
  obtain ⟨b0,b1,bRest,hbL⟩ := exposeBounds hinfo
  rw [hbL] at haux
  dsimp only at haux
  have hlenRest : 2 + bRest.length = 984 := by
    have := hinfo.bLen; rw [hbL] at this; simp at this; omega
  have hperm := canonEvsAux_perm bRest b1 2 propL [] haux le_rfl hlenRest
    (by simp [hbL])
    (fun r hr => by rw [hbL, show 2 + r = r + 1 + 1 by omega]; simp [List.getD_eq_getElem?_getD])
  have hce : canonEvs = (canonEvsAux b1 [] propL bRest).reverse := by
    unfold canonEvs; rw [hbL]
  exact transferPerm canonEvs (canonEvsAux b1 [] propL bRest) _ hce hperm

end C94.Cert
