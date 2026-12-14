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
end
end C94.Obstruction
