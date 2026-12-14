module
-- Necessary counts on a concrete family. The first part applies to every feasible packing.
public import Frontier

@[expose] public section

namespace WU6.Frontier
open Classical C94 C94.Cert C94.Six
open C94.Obstruction (money err positive_bound)
open WUChannel (sum_cons sum_app per_item)
open WUChannel.Slots.Early (bad best perm)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

lemma row_exact :
    weightOf (cap (1/6)) row6 = 113182997/67909800 := by
  simp only [row6,sum_cons,show weightOf (cap (1/6)) [] = 0 from rfl]
  norm_num [cap,x1,x342,x582,x870,x865,x846,Item.size,min_def]

theorem every_packing {I : List Item} {n : ℕ} (hi : I.Perm (copies n))
    {P : List (List Item)} (hp : IsPacking I P) :
    (113182997:ℝ)/67909800*n ≤ P.length + (2:ℝ)/3 * bridges P := by
  have h := capacity (d:=1/6) (by norm_num) (by norm_num) P hp.1
  rw [weightOf_perm _ (hp.2.trans hi),copy_weight,row_exact] at h
  linarith only [h]

theorem must_mix (B : OnlineAlg) (hf : B.Feasible) (n : ℕ) (K : ℝ) :
    ((B.cost (bad n):ℝ) ≤ 1.56 * OPT (bad n) + K →
      (15999993:ℝ)/100000000*n ≤ bridges (B.packing (bad n)) + (3:ℝ)/2*K) ∧
    ((B.cost (bad n):ℝ) ≤ 1.55 * OPT (bad n) + K →
      (17499993:ℝ)/100000000*n ≤ bridges (B.packing (bad n)) + (3:ℝ)/2*K) := by
  have h := every_packing (perm n) (B.isPacking hf (bad n))
  have hn := Nat.cast_nonneg (α:=ℝ) n
  rw [best,Constant94a.OnlineAlg.cost]
  constructor <;> intro hu <;> linarith only [hn,h,hu]

-- A more selective obstruction for adapters retaining a certified core subsequence.
def clipped (x : Item) := min (money x) (cap (233/2500) x)

lemma clipped_row : rate ≤ weightOf clipped row6 := by
  simp only [row6,sum_cons,show weightOf clipped [] = 0 from rfl]
  unfold rate
  have h1 : (1:ℝ)/1 ≤ clipped x1 := le_min money1
    (by norm_num [cap,x1,Item.size,min_def])
  have h2 : (4264499527058857:ℝ)/10000000000000001 ≤ clipped x342 := le_min money342
    (by norm_num [cap,x342,Item.size,min_def])
  have h3 : (627254105112399:ℝ)/5000000000000002 ≤ clipped x582 := le_min money582
    (by norm_num [cap,x582,Item.size,min_def])
  have h4 : (13559101039740:ℝ)/2500000000000003 ≤ clipped x870 := le_min money870
    (by norm_num [cap,x870,Item.size,min_def])
  have h5 : (55682227834181:ℝ)/10000000000000029 ≤ clipped x865 := le_min money865
    (by norm_num [cap,x865,Item.size,min_def])
  have h6 : (63129634076677:ℝ)/10000000000000005 ≤ clipped x846 := le_min money846
    (by norm_num [cap,x846,Item.size,min_def])
  linarith only [h1,h2,h3,h4,h5,h6]

def Linked (I J Drop Virtual : List Item) (P : List (List Item)) (N : ℕ) : Prop :=
  I.Perm (J ++ P.flatten ++ Drop) ∧
  (∀ b ∈ P, load b ≤ 1) ∧ weightOf money J ≤ weightOf money Virtual ∧
  c94.cost Virtual + P.length ≤ N

lemma per_drop (D : List Item) : weightOf clipped D ≤ D.length := by
  have h := List.sum_le_length_nsmul (D.map clipped) (1:ℝ) (by
    intro r hr
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
    refine le_trans (min_le_right _ _) ?_
    unfold cap
    split
    · exact le_rfl
    split
    · exact le_trans (min_le_left _ _) (by norm_num)
    · exact x.le_one)
  simpa [weightOf] using h

theorem routed {n N : ℕ} {I J Drop Virtual : List Item} {P : List (List Item)}
    (hi : I.Perm (copies n)) (h : Linked I J Drop Virtual P N) :
    rate*n ≤ N + err tbl + Drop.length + (1483:ℝ)/2500 * bridges P := by
  obtain ⟨hperm,hfit,hlen,hcost⟩ := h
  have h1 := mul_le_mul_of_nonneg_left clipped_row (Nat.cast_nonneg (α:=ℝ) n)
  rw [←copy_weight,←weightOf_perm clipped hi,weightOf_perm clipped hperm,sum_app,sum_app] at h1
  have h2 : weightOf clipped J ≤ weightOf money J :=
    per_item (fun _ => min_le_left _ _) _
  have h3 : weightOf money Virtual ≤ (c94.cost Virtual:ℝ) + err tbl :=
    positive_bound tbl tbl_WF _
  have h4 : weightOf clipped P.flatten ≤ weightOf (cap (233/2500)) P.flatten :=
    per_item (fun _ => min_le_right _ _) _
  have h5 := capacity (d:=233/2500) (by norm_num) (by norm_num) P hfit
  have h6 : (c94.cost Virtual:ℝ) + P.length ≤ N := by exact_mod_cast hcost
  linarith only [h1,h2,h3,h4,h5,h6,hlen,per_drop Drop]

theorem next_design {n N : ℕ} {J Drop Virtual : List Item} {P : List (List Item)}
    (h : Linked (bad n) J Drop Virtual P N) (K : ℝ) :
    ((N:ℝ) ≤ 1.56 * OPT (bad n) + K →
      (9205600335:ℝ)/1000000000000*n ≤
        Drop.length + (1483:ℝ)/2500 * bridges P + K + err tbl) ∧
    ((N:ℝ) ≤ 1.55 * OPT (bad n) + K →
      (19205600335:ℝ)/1000000000000*n ≤
        Drop.length + (1483:ℝ)/2500 * bridges P + K + err tbl) := by
  have h1 := routed (perm n) h
  have h2 := mul_le_mul_of_nonneg_right size_rate.le (Nat.cast_nonneg (α:=ℝ) n)
  rw [best]
  constructor <;> intro h3 <;> linarith only [h1,h2,h3]
end
end WU6.Frontier
