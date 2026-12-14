module
public import Six

@[expose] public section

namespace C94.Six
open C94.Obstruction (positive_bound err money)
open Classical C94.Cert
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
attribute [local irreducible] propL bL resL
def copies (n : Nat) : List Item := (List.replicate n row6).flatten
def big (x : Item) : ℝ := if 1/2 < x.size then 1 else 0
lemma weight_cons (f : Item → ℝ) (x : Item) (xs : List Item) :
    weightOf f (x::xs) = f x + weightOf f xs := by simp [weightOf]
lemma bigBound (l : List Item) :
    (load l ≤ 1/2 → weightOf big l = 0) ∧ (load l ≤ 1 → weightOf big l ≤ 1) := by
  induction l with
  | nil => simp [weightOf]
  | cons x l ih =>
    rw [load_cons,weight_cons]
    have hx := x.pos
    have hl := load_nonneg l
    constructor
    · intro h
      rw [big,ite_eq_right (by linarith),ih.1 (by linarith),add_zero]
    · intro h
      rw [big]
      split
      · rw [ih.1 (by linarith),add_zero]
      · rw [zero_add];exact ih.2 (by linarith)
lemma copy_weight (f : Item → ℝ) (n : Nat) :
    weightOf f (copies n) = n * weightOf f row6 := by
  rw [copies,weightOf_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
lemma copy_opt (n : Nat) : OPT (copies n) = n := by
  have hb : weightOf big row6 = 1 := by
    simp only [row6,weight_cons]
    have he : weightOf big [] = 0 := rfl
    rw [he]
    norm_num [big,Item.size,x1,x342,x582,x870,x865,x846]
  apply le_antisymm
  · have h : IsPacking (copies n) (List.replicate n row6) := by
      refine ⟨fun b hb => ?_, List.Perm.refl _⟩
      have h' : b = row6 := (List.mem_replicate.mp hb).2
      rw [h',full]
      norm_num
    simpa using OPT_le h
  · obtain ⟨P,hp,he⟩ := OPT_spec (copies n)
    have hl : weightOf big (copies n) ≤ (P.length : ℝ) := by
      rw [←weightOf_perm big hp.2,weightOf_flatten]
      simpa using list_sum_le (l:=P) (g:=fun _ => (1:ℝ))
        (fun b h => (bigBound b).2 (hp.1 b h))
    rw [copy_weight,hb,mul_one,he] at hl
    exact_mod_cast hl
theorem all_orders {I : List Item} {n : Nat} (h : I.Perm (copies n)) :
    rate * n ≤ (c94.cost I:ℝ) + err tbl := by
  have hq : weightOf money I ≤ (c94.cost I:ℝ) + err tbl := positive_bound tbl tbl_WF I
  rw [weightOf_perm money h,copy_weight] at hq
  rw [mul_comm];exact le_trans (mul_le_mul_of_nonneg_left expensive (Nat.cast_nonneg _)) hq
theorem no_additive {r : ℝ} (hr : r < rate) (C : ℝ) :
    ∃ I, r * OPT I + C < (c94.cost I:ℝ) := by
  have hp := sub_pos.mpr hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((C+err tbl)/(rate-r))
  rw [div_lt_iff₀ hp] at hn
  refine ⟨copies n,?_⟩
  rw [copy_opt]
  linarith only [hn, all_orders (n:=n) (I:=copies n) (List.Perm.refl _)]
theorem lower : (rate : EReal) ≤ c94.asymptoticRatio := by
  have key : ∀ ε : ℝ, 0 < ε → ((rate-ε:ℝ):EReal) ≤ c94.asymptoticRatio := by
    intro ε he
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro k
    obtain ⟨m,hm⟩ := exists_nat_gt (err tbl / ε)
    let n := k+m+1
    have hn : k ≤ n := by unfold n;omega
    have hnm : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by unfold n;omega)
    have hp : 0 < (n:ℝ) := by unfold n;positivity
    have hx := (div_lt_iff₀ he).mp (hm.trans_le hnm)
    refine ⟨n,hn,?_⟩
    unfold Constant94a.OnlineAlg.worstRatio
    apply le_iSup₂_of_le (copies n) (copy_opt n)
    rw [EReal.coe_le_coe_iff,le_div_iff₀ hp]
    linarith only [hx,all_orders (n:=n) (I:=copies n) (List.Perm.refl _)]
  induction h' : c94.asymptoticRatio using EReal.rec with
  | bot =>
    have := key 1 one_pos
    rw [h'] at this
    exact absurd this (not_le.mpr (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    apply le_of_forall_pos_le_add
    intro ε he
    have hx := key ε he
    rw [h',EReal.coe_le_coe_iff] at hx
    linarith only [hx]
theorem rate_decimal : (1569205600335347181:ℝ)/1000000000000000000 < rate := by
  norm_num [rate]

theorem strict_lower :
    (((1569205600335347181:ℝ)/1000000000000000000:ℝ):EReal) < c94.asymptoticRatio :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr rate_decimal) lower

theorem cannot_156 (C : ℝ) : ∃ I, (1.56:ℝ) * OPT I + C < (c94.cost I:ℝ) :=
  no_additive (lt_trans (by norm_num) size_rate) C
end
end C94.Six
