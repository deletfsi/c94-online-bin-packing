module
public import C94.FinalCheck
public import Special
public import Join

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced Eval
set_option autoImplicit false
set_option maxHeartbeats 2000000
attribute [local irreducible] propL bL resL records
variable {p : Record} {b : Parcel}
lemma wholeAndGap (hv : Valid p) (ht : th p b = true) (ha : ac p b = true)
    (hall : chart.all (low p b) = true)
    (valid : chart.all standardOK = true) (order : chart.map Column.j = List.range' 2 982)
    (j : Nat) (hj : j ∈ Finset.Icc 2 tbl.M) :
    fits b.whole (tbl.b j,Menu.low (which p hv) j) ∧
      (tbl.b j < mid p.row → fits b.gap (tbl.b j,Menu.low (which p hv) j)) := by
  obtain ⟨h2,hh⟩ := Finset.mem_Icc.mp hj
  have hu : j ≤ 983 := hh
  by_cases hth : tbl.IsThr (mid p.row) j
  · have hp := (th_spec hv ht j h2).2 hth
    rw [Menu.low.eq_def,ite_eq_left hth.2.1,ite_eq_left hth]
    exact ⟨hp.1,fun _ => hp.2.1⟩
  by_cases hanc : p.a = j
  · obtain ⟨hl,hs,hw,_⟩ := ac_spec hv ha j h2 hanc
    rw [Menu.low.eq_def,ite_eq_left hl,ite_eq_right hth,ite_eq_left ((anch_eq p h2).mpr hanc)]
    exact ⟨hw,fun h => False.elim ((not_lt.mpr hs) h)⟩
  have hne := mt (th_spec hv ht j h2).1.mp hth
  have hm : j ∈ chart.map Column.j := by rw [order];exact List.mem_range'_1.mpr ⟨h2,by omega⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  have hcol := List.all_eq_true.mp valid c hc
  rw [standardOK,Bool.and_eq_true,eq_val,edge_val] at hcol
  have hbest := main_spec p hv hcol.2 h2 hu hanc hth
  have hlo := List.all_eq_true.mp hall c hc
  simp only [low,Bool.or_eq_true,Nat.beq_eq,hne,hanc,or_self,ite_false,Bool.and_eq_true] at hlo
  have hd : 0 < (selectP (half p) c.data).den*(p.w.2+1) :=
    Nat.mul_pos (col_spec p hv hcol.2).1 (Nat.succ_pos _)
  constructor
  · have h' := dom hd hlo.1
    rw [hcol.1,hbest] at h'
    exact h'
  · intro hx
    have h' : lt c.sz (half p) = true := by rw [lt_val,valmid,hcol.1];exact hx
    have hg := hlo.2
    simp only [h',Bool.not_true,Bool.false_eq_true,false_or] at hg
    have hm' := dom hd hg
    rw [hcol.1,hbest] at hm'
    exact hm'
lemma dens {D : Nat} (hv : Valid p) (hk : columnOK tinyChart = true)
    (h : le (times (densityF p) (scale,0)) (D,0) = true) :
    Menu.density (which p hv) * scale ≤ D := by
  rw [rle,rtimes,tiny_spec hk p hv,rnat,rnat] at h
  exact density_bound hv _ h
theorem connected (hp : p ∈ records.flat) (hg : Good (p,b))
    (valid : chart.all standardOK = true) (order : chart.map Column.j = List.range' 2 982)
    (hk : columnOK tinyChart = true) : CoveredBy p hp b := by
  let hv := Tree.all_valid records_ok p hp
  obtain ⟨hall,he⟩ := hg
  change extra p b = true at he
  simp only [extra,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hy,hw⟩,hd⟩,hh⟩,ht⟩,ha⟩ := he
  refine ⟨hy,⟨dens hv hk hw,?_⟩,⟨dens hv hk hd,?_⟩⟩
  · intro z hz
    rw [Menu.whole,Finset.mem_union,Finset.mem_union] at hz
    rcases hz with (hz|hz)|hz
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      exact (wholeAndGap hv ht ha hall valid order j hj).1
    · exact upper_spec hv ht ha z hz
    · exact hg_spec hv hh z hz
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hi,hs⟩ := Finset.mem_filter.mp hj
    exact (wholeAndGap hv ht ha hall valid order j hi).2 hs
theorem assemble {l : List Pair} (g : Checked l) (hr : l.map Prod.fst = records.flat)
    (hb : l.map Prod.snd = packets) (valid : chart.all standardOK = true)
    (order : chart.map Column.j = List.range' 2 982) (hk : columnOK tinyChart = true) :
    Coverage packets := by
  intro p hp
  have h : p ∈ l.map Prod.fst := hr.symm ▸ hp
  obtain ⟨⟨r,b⟩,hu,rfl⟩ := List.mem_map.mp h
  refine ⟨b,?_,connected hp (g (r,b) hu) valid order hk⟩
  rw [← hb]
  exact List.mem_map.mpr ⟨(r,b),hu,rfl⟩
end C94.Temporal.Speed
