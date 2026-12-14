module
public import Dom

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced Eval
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local irreducible] propL bL resL records
variable {p : Record} {b : Parcel}
lemma valmid (p : Record) : val (half p) = mid p.row := by
  rw [←rat_eq,rmid,middle_eq]
lemma th_spec (hv : Valid p) (h : th p b = true) (j : Nat) (h2 : 2 ≤ j) :
    (p.k = j ↔ tbl.IsThr (mid p.row) j) ∧
    (tbl.IsThr (mid p.row) j → fits b.whole (tbl.b j,p.row.u) ∧
      fits b.gap (tbl.b j,p.row.u) ∧ fits b.whole (p.row.x,p.row.v)) := by
  unfold th at h
  split at h
  · rename_i h0
    rw [le_val,valT] at h
    have hn : ¬ tbl.IsThr (mid p.row) j := by
      intro hj
      have h' : p.row.y ≤ 1/3 := h
      exact (not_lt_of_ge (tbl_WF.large_lo j h2 hj.2.1))
        (hj.2.2.1.trans_le (hv.valid.ty.le.trans h'))
    simp [hn,h0,show 0 ≠ j by omega]
  · simp only [Bool.and_eq_true,Nat.ble_eq,lt_val,le_val,edge_val,valmid] at h
    obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hx⟩,hy⟩,hw⟩,hg⟩,hh⟩ := h
    have ht : tbl.IsThr (mid p.row) p.k := ⟨ha,hb,hx,hy⟩
    have he : p.k = j ↔ tbl.IsThr (mid p.row) j :=
      ⟨fun e => e ▸ ht, fun hj => isThr_unique tbl_WF ht hj⟩
    refine ⟨he,fun hj => ?_⟩
    rw [← he.mpr hj,← edge_val]
    exact ⟨chk_spec hw,chk_spec hg,chk_spec hh⟩
lemma ac_spec (hv : Valid p) (h : ac p b = true) (j : Nat) (h2 : 2 ≤ j) (ha : p.a = j) :
    j ≤ tbl.L ∧ mid p.row ≤ tbl.b j ∧
    fits b.whole (tbl.b j,tbl.zA p.row.y p.row.w j) ∧
    fits b.whole (tbl.ancG p.row.y j,tbl.zA p.row.y p.row.w j+tbl.ancB p.row.y p.row.w j) := by
  subst j
  have hl := (hv.valid.anc p.a ((anch_eq p h2).mpr rfl)).2.1
  have hn : p.a ≠ 0 := by omega
  simp only [ac,hn,ite_false,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hs,hw⟩,hd⟩,he⟩,hc⟩,hh⟩,hlow⟩ := h
  rw [le_val,valmid,edge_val] at hlow
  have sg' : val (sg p) = tbl.ancG p.row.y p.a := by
    rw [sg,sub_spec hs,plus_val,val1,edge_val]
    change 1 - (p.row.y + tbl.ub p.a) = 1 - p.row.y - tbl.ub p.a
    ring
  have dt' : val (delta p) = tbl.ancB p.row.y p.row.w p.a := by
    rw [delta,times_val,sub_spec hw,sub_spec hd,val1,edge_val,sg']; rfl
  have ba' : val (ba p) = tbl.zA p.row.y p.row.w p.a := by
    rw [ba,div_spec,sub_spec he,times_val,plus_val,val1,portion_val _ h2 hl,dt']; rfl
  have ho := chk_spec hc
  have hi := chk_spec hh
  rw [edge_val,ba'] at ho
  rw [sg',plus_val,ba',dt'] at hi
  exact ⟨hl,hlow,ho,hi⟩
lemma upper_spec (hv : Valid p) (ht : th p b = true) (ha : ac p b = true)
    (z : Proxy) (hz : z ∈ Menu.highs (mid p.row) p.row) : fits b.whole z := by
  rw [Menu.highs,Finset.mem_union] at hz
  rcases hz with hz|hz
  · split at hz
    · rename_i hex
      obtain ⟨j,hj⟩ := hex
      rw [Finset.mem_singleton] at hz
      subst z
      exact ((th_spec hv ht j hj.1).2 hj).2.2
    · exact (Finset.notMem_empty _ hz).elim
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hj
    have h2 := (Finset.mem_Icc.mp hi).1
    exact (ac_spec hv ha j h2 ((anch_eq p h2).mp hj)).2.2.2
end C94.Temporal.Speed
