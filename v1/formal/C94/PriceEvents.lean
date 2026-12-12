-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.PricePerm

@[expose] public section
namespace C94.Cert
set_option Elab.async false
set_option maxRecDepth 200000
open Classical Finset
attribute [local irreducible] propL bL resL canonEvs

lemma canonEvs_class_perm (hinfo : AllRowsInfo) (hrows : checkAllRowsOK = true)
    (j : Nat) (hj2 : 2 ≤ j) (hj904 : j ≤ 984) :
    ((canonEvs.map (·.1)).filter (fun ev => Nat.beq ev.j j)).Perm
      ((classRow j).2.map (fun e => mkVolEv j (rowVol j (bL.getD (j - 1) (0, 1)) e) e.2.2.2)) := by
  have hp := (canonEvs_perm hinfo hrows).filter (fun ev => Nat.beq ev.j j)
  have hnd : (propL.map (·.1)).Nodup := by rw [hinfo.propKeys]; exact List.nodup_range'
  have hjmem : j ∈ propL.map (·.1) := by rw [hinfo.propKeys]; exact List.mem_range'_1.2 ⟨hj2, by omega⟩
  obtain ⟨⟨jg, D, items⟩, hm, hjg⟩ := List.mem_map.1 hjmem
  dsimp only at hjg; subst hjg
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  have hcr : classRow jg = (D, items) := by
    unfold classRow; rw [find_eq_of_mem_nodup (·.1) propL (jg, D, items) hm hnd]; simp
  rw [hcr]
  have hdisj : ∀ r ∈ pre ++ post, r.1 ≠ jg := by
    intro r hr heq
    have h1 : (propL.map (·.1)) = pre.map (·.1) ++ jg :: post.map (·.1) := by
      rw [hsplit]; simp
    rw [h1, List.nodup_append] at hnd
    rcases List.mem_append.1 hr with hrp | hrq
    · exact hnd.2.2 jg (by simp [← heq, List.mem_map_of_mem hrp]) jg (by simp) rfl
    · have := (List.nodup_cons.1 hnd.2.1).1
      exact this (heq ▸ List.mem_map_of_mem hrq)
  have hfilter_zero : ∀ l : List (Nat × Nat × List (Nat × Nat × Nat × Nat)),
      (∀ r ∈ l, r.1 ≠ jg) →
      (l.flatMap (fun r => r.2.2.map (fun e => mkVolEv r.1 (rowVol r.1 (bL.getD (r.1 - 1) (0, 1)) e) e.2.2.2))).filter
        (fun ev => Nat.beq ev.j jg) = [] := by
    intro l hl
    rw [List.filter_eq_nil_iff]
    intro ev hev
    simp only [List.mem_flatMap, List.mem_map] at hev
    obtain ⟨r, hr, e, _, rfl⟩ := hev
    rw [mkVolEv_j]
    exact by simp [hl r hr]
  have hfilter_self :
      (items.map (fun e => mkVolEv jg (rowVol jg (bL.getD (jg - 1) (0, 1)) e) e.2.2.2)).filter
        (fun ev => Nat.beq ev.j jg) =
      items.map (fun e => mkVolEv jg (rowVol jg (bL.getD (jg - 1) (0, 1)) e) e.2.2.2) := by
    rw [List.filter_eq_self]
    intro ev hev
    rw [List.mem_map] at hev
    obtain ⟨e, _, rfl⟩ := hev
    simp [mkVolEv_j]
  rw [hsplit, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append,
      hfilter_zero pre (fun r hr => hdisj r (by simp [hr])),
      hfilter_zero post (fun r hr => hdisj r (by simp [hr])),
      hfilter_self] at hp
  simpa using hp


end C94.Cert
