module
public import Knock

@[expose] public section

namespace C94.Six
open C94.Obstruction (rp money indicator med little)
open Classical C94.Cert C94.Temporal.Num C94.Temporal.Eval C94.Temporal.Speed
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option Elab.async false
attribute [local irreducible] propL bL resL records
def x1 : Item := ⟨67909801/135819600, by norm_num, by norm_num⟩
theorem money1 : (1:ℝ)/1 ≤ money x1 := by
  have h : 1/2 < x1.size := by norm_num [x1,Item.size]
  rw [money,wt,ite_eq_left h]
  change (1:ℝ)/1 ≤ chargeOf (1/2) 1 x1.size
  rw [indicator,ite_eq_left h];norm_num
def x342 : Item := ⟨15091067/45273200, by norm_num, by norm_num⟩
theorem money342 : (4264499527058857:ℝ)/10000000000000001 ≤ money x342 := by
  have h := med 342 (by decide) (by decide) x342 (15091067,45273199) (4264499527058857,10000000000000000)
    (by norm_num [x342,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def x582 : Item := ⟨19402801/135819600, by norm_num, by norm_num⟩
theorem money582 : (627254105112399:ℝ)/5000000000000002 ≤ money x582 := by
  have h := little 582 (by decide) (by decide) x582 (19402801,135819599) (627254105112399,5000000000000001)
    (by norm_num [x582,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def x870 : Item := ⟨1012691/135819600, by norm_num, by norm_num⟩
theorem money870 : (13559101039740:ℝ)/2500000000000003 ≤ money x870 := by
  have h := little 870 (by decide) (by decide) x870 (1012691,135819599) (13559101039740,2500000000000002)
    (by norm_num [x870,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def x865 : Item := ⟨346687/45273200, by norm_num, by norm_num⟩
theorem money865 : (55682227834181:ℝ)/10000000000000029 ≤ money x865 := by
  have h := little 865 (by decide) (by decide) x865 (346687,45273199) (55682227834181,10000000000000028)
    (by norm_num [x865,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def x846 : Item := ⟨1181041/135819600, by norm_num, by norm_num⟩
theorem money846 : (63129634076677:ℝ)/10000000000000005 ≤ money x846 := by
  have h := little 846 (by decide) (by decide) x846 (1181041,135819599) (63129634076677,10000000000000004)
    (by norm_num [x846,Item.size,val]) (by decide +kernel)
  norm_num [val] at h ⊢
  exact h
def row6 := [x1,x342,x582,x870,x865,x846]
theorem full : load row6 = 33954899/33954900 := by
  simp only [row6,load_cons,load_nil]
  norm_num [Item.size,x1,x342,x582,x870,x865,x846]
def rate : ℝ := 6538356668063979934627257316170938116001757285790532035036631235685762243663951/4166666666666687916666666666699458333333333352870833333333337880000000000000290
theorem expensive : rate ≤ weightOf money row6 := by
  simp only [weightOf,row6,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  unfold rate
  linarith only [money1,money342,money582,money870,money865,money846]
theorem size_rate : 1569205600335/1000000000000 < rate := by norm_num [rate]
end
end C94.Six
