module
public import Floor
public import Dom

@[expose] public section

namespace C94.Obstruction
open Classical C94.Cert C94.Temporal.Num C94.Temporal.Eval C94.Temporal.Speed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false
attribute [local irreducible] propL bL resL records
def unit (v : F) : F := if lt (1,1) v then (1,0) else (0,0)
def mass (j : Nat) : F :=
  divF (sw (vv j) unit (items j)) (sw (fun i => (i,0)) id (items j))
lemma value_mass (j : Nat) (h1 : 342 < j) (h2 : j ≤ 983) :
    val (mass j) = tbl.zS (1/2) 1 j := by
  have hnd := items_ok h1 (show j ≤ 984 by omega)
  rw [mass,div_spec,←rat_eq,←rat_eq,sw_spec,meanCounts,weighted_eq _ _ hnd,weighted_eq _ _ hnd]
  unfold Table.zS
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have he : val (vv j i) = i * tbl.ub j := by
      have hj : j ≠ 984 := by omega
      simp only [vv,hj,ite_false,times_val,edge_val,Table.ub]
      simp [val]
    change lookup (items j) i * (rat (unit (vv j i)):ℝ) =
      lookup (items j) i * chargeOf (1/2) 1 (i * tbl.ub j)
    rw [rat_eq,indicator,unit]
    simp only [apply_ite val,lt_val,valH,val1,val0,he]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Rat.cast_natCast,mul_comm];rfl
def money := wt tbl (1/2) rp
lemma little (j : Nat) (h1 : 342 < j) (h2 : j ≤ 983) (x : Item) (s r : F)
    (he : x.size = val s) (hc : lt (edge j) s && le s (edge (j-1)) && le r (mass j)) :
    val r ≤ money x := by
  simp only [Bool.and_eq_true,lt_val,le_val,edge_val,value_mass _ h1 h2,← he] at hc
  rw [money,tbl_WF.wt_small _ _ (j:=j) (by omega) h1 h2 hc.1.1 hc.1.2]
  exact hc.2
lemma med (j : Nat) (h1 : 2 ≤ j) (h2 : j ≤ 342) (x : Item) (s r : F)
    (he : x.size = val s)
    (hc : lt (edge j) s && le s (edge (j-1)) && lt (edge (j-1)) (1,1) &&
      le r (divF (portion j) (plus (1,0) (portion j)))) :
    val r ≤ money x := by
  simp only [Bool.and_eq_true,lt_val,le_val,edge_val,← he,valH,div_spec,plus_val,val1,
    portion_val _ h1 h2] at hc
  have hn : ¬ tbl.IsThr (1/2) j := fun h => (not_le.mpr hc.1.2) h.2.2.2
  rw [money,tbl_WF.wt_large _ _ (j:=j) h1 h2 hc.1.1.1 hc.1.1.2,ite_eq_right hn]
  change (val r ≤ if (none:Option Nat) = some j then _ else tbl.zL (1/2) 1 j)
  rw [ite_eq_right (by simp),bigAvg tbl_WF h1 h2];exact hc.2
def x1 : Item := ⟨2120001/4240000, by norm_num, by norm_num⟩
theorem money1 : (1:ℝ)/1 ≤ money x1 := by
  have h : 1/2 < x1.size := by norm_num [x1,Item.size]
  rw [money,wt,ite_eq_left h]
  change (1:ℝ)/1 ≤ chargeOf (1/2) 1 x1.size
  rw [indicator,ite_eq_left h];norm_num
def x342 : Item := ⟨4240003/12720000, by norm_num, by norm_num⟩
theorem money342 : (473009683045664:ℝ)/1111111111111111 ≤ money x342 := by
  have h := med 342 (by decide) (by decide) x342 (4240003,12719999) (473009683045664,1111111111111110)
    (by norm_num [x342,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def x640 : Item := ⟨428241/4240000, by norm_num, by norm_num⟩
theorem money640 : (877981855835469:ℝ)/10000000000000004 ≤ money x640 := by
  have h := little 640 (by decide) (by decide) x640 (428241,4239999) (877981855835469,10000000000000003)
    (by norm_num [x640,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def x694 : Item := ⟨251751/4240000, by norm_num, by norm_num⟩
theorem money694 : (513578048034112:ℝ)/9999999999999995 ≤ money x694 := by
  have h := little 694 (by decide) (by decide) x694 (251751,4239999) (513578048034112,9999999999999994)
    (by norm_num [x694,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def x902 : Item := ⟨80003/12720000, by norm_num, by norm_num⟩
theorem money902 : (11471508545809:ℝ)/2499999999999995 ≤ money x902 := by
  have h := little 902 (by decide) (by decide) x902 (80003,12719999) (11471508545809,2499999999999994)
    (by norm_num [x902,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def row5 := [x1,x342,x640,x694,x902]
theorem full : load row5 = 847999/848000 := by
  simp only [row5,load_cons,load_nil]
  norm_num [Item.size,x1,x342,x640,x694,x902]
def rate : ℝ := 87191850474798660528357093167201444827903098307705781321706871/55555555555555433333333333333345000000000000022222222222222220
theorem expensive : rate ≤ weightOf money row5 := by
  simp only [weightOf,row5,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  unfold rate
  linarith only [money1,money342,money640,money694,money902]
theorem size_rate : 1569453308546/1000000000000 < rate := by norm_num [rate]
end
end C94.Obstruction
