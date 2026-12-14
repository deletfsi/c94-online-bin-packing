module
public import PriceSound
public import Extras

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced Eval
set_option autoImplicit false
set_option maxHeartbeats 2400000
attribute [local irreducible] propL bL resL records
lemma valDen (x : F) : val (x.1,x.2) = val x := rfl
@[simp] lemma redge (j : Nat) : rat (edge j) = bd j := by apply inject; simp
@[simp] lemma rnat (i : Nat) : rat (i,0) = i := by simp [rat]
lemma vsmall {j : Nat} (hj : j ≠ 984) : VR (vv j) = sizeAt j := by
  funext i
  simp only [vv,hj,ite_false,VR,rtimes,rnat,redge,sizeAt,ub]
lemma vtiny : VR (vv 984) = reserve := by
  funext i
  simp [vv,VR,reserve]
lemma meanCounts (l : Shares) :
    rat (sw (fun i => (i,0)) id l) = weighted l Nat.cast := by
  rw [sw_spec];simp
lemma asSmall (j : Nat) (hj : 342 < j) (hh : j ≤ 983) (p : Record) :
    theoretical (model j) p = smallPrice j p := by
  have hn : j ≠ 984 := by omega
  simp only [theoretical,model,not_le.mpr hj,ite_false,hn,vsmall hn, Bool.true_and,meanCounts,
    smallPrice,total,sizeAt]
lemma asTiny (p : Record) :
    theoretical (model 984) p = total (items 984) reserve p / tinyB := by
  have hb : rat tinyF = tinyB := by norm_num [rat,tinyF,tinyB]
  simp only [theoretical,model,show ¬984 ≤ 342 by decide,ite_false,ite_true,vtiny,
    Bool.true_and,total,hb]
lemma mixWeights (d : F) (hd : le d (1,0) = true) (f : Nat → ℚ) :
    weighted (pairList d) f = (1-rat d)*f 1+rat d*f 2 := by
  have hb : d.1 ≤ d.2+1 := by simpa [Num.le] using hd
  simp only [weighted,pairList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    raw,rat,Nat.cast_sub hb,Nat.cast_add,Nat.cast_one]
  field_simp
lemma asLarge {c : Column} (hl : c.j ≤ 342) (hc : columnOK c = true)
    (p : Record) (ht : ¬ (threshold p c.j = true)) (ha : p.a ≠ c.j) :
    theoretical (model c.j) p = largePrice c.j p := by
  have hd : le (portion c.j) (1,0) = true := by
    simp only [columnOK,Bool.and_eq_true,hl,ite_true] at hc
    exact hc.1.1
  have hn : c.j ≠ 984 := by omega
  simp only [theoretical,model,hl,ite_true,vsmall hn,Bool.false_and,Bool.false_eq_true,ite_false,
    sub_zero,mixWeights _ hd,rplus,rone,largePrice,ht,ha,sizeAt,Nat.cast_one,one_mul,Nat.cast_ofNat]
lemma mix_raw (p : Record) (hv : Valid p) (a : Piece) (hd : 0 < a.den) :
    raw (billN p a,a.den*(p.w.2+1)) = mix p a := by
  have hw : le p.w (1,0) = true := le_val.mpr (by rw [val1];exact hv.valid.w1)
  have hx : p.w.1 ≤ p.w.2+1 := by simpa [Num.le] using hw
  simp only [mix,billN,raw,rat,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_one]
  field_simp
lemma tiny_spec (hc : columnOK tinyChart = true) (p : Record) (hv : Valid p) :
    rat (densityF p) = rho p := by
  obtain ⟨hd,he⟩ := col_spec p hv hc
  change theoretical (model 984) p = _ at he
  rw [asTiny] at he
  unfold densityF
  dsimp only
  rw [rtimes,rraw,mix_raw p hv _ hd,←he];rfl
lemma main_spec {c : Column} (p : Record) (hv : Valid p) (hc : columnOK c = true)
    (hl : 2 ≤ c.j) (hh : c.j ≤ 983) (ha : p.a ≠ c.j)
    (ht : ¬tbl.IsThr (mid p.row) c.j) :
    ((raw (billN p (selectP (half p) c.data),
       (selectP (half p) c.data).den*(p.w.2+1))):ℝ) = Menu.low (which p hv) c.j := by
  obtain ⟨hd,he⟩ := col_spec p hv hc
  rw [mix_raw p hv _ hd,←he]
  by_cases hs : c.j ≤ 342
  · rw [asLarge hs hc p (mt (thresh_eq p hl hs).mp ht) ha,large_eq p hl hs hv]
  · rw [asSmall _ (not_le.mp hs) hh,small_eq _ (not_le.mp hs) hh p hv]
end C94.Temporal.Speed
