module
-- An asymptotic lower bound on G, independent of the new pricing upper bound.
public import Blocked

@[expose] public section

namespace WU6.Blocked
open Classical C94 C94.Cert C94.Six
open C94.Obstruction (positive_bound err money)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

def loss : ℝ := |money x342 - money (fake .u)|
lemma bounded_loss (n : ℕ) :
    weightOf money (bad n) ≤ weightOf money (run (bad n)).input + loss := by
  cases n with
  | zero =>
    have he : (run (bad 0)).input = bad 0 := rfl
    rw [he]; exact le_add_of_nonneg_right (abs_nonneg _)
  | succ n =>
    rw [virtual_bad]
    have he : bad (n+1) = copiesOf short (n+1) ++ [x342] ++ List.replicate n x342 := by
      rw [bad,List.replicate_succ,List.append_assoc];rfl
    rw [he]
    simp only [weightOf,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,loss]
    linarith only [le_abs_self (money x342 - money (fake .u))]

theorem lower_cost (n : ℕ) :
    rate * n ≤ (G.cost (bad n):ℝ) + (err tbl + loss) := by
  rw [G,num_bins]
  have hp : weightOf money (run (bad n)).input ≤
      (c94.cost (run (bad n)).input:ℝ) + err tbl :=
    positive_bound tbl tbl_WF _
  have hl := bounded_loss n
  rw [weightOf_perm money (perm n),copy_weight] at hl
  have hm := mul_le_mul_of_nonneg_left expensive (Nat.cast_nonneg (α:=ℝ) n)
  unfold run at hp hl
  linarith only [hm,hl,hp]

theorem no_additive {r : ℝ} (hr : r < rate) (C : ℝ) :
    ∃ I, r * OPT I + C < (G.cost I:ℝ) := by
  have hp := sub_pos.mpr hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((C+(err tbl + loss))/(rate-r))
  rw [div_lt_iff₀ hp] at hn
  refine ⟨bad n,?_⟩
  rw [best]
  linarith only [hn,lower_cost n]
theorem lower : (rate : EReal) ≤ G.asymptoticRatio := by
  have key : ∀ ε : ℝ, 0 < ε → ((rate-ε:ℝ):EReal) ≤ G.asymptoticRatio := by
    intro ε he
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro k
    obtain ⟨m,hm⟩ := exists_nat_gt ((err tbl + loss) / ε)
    let n := k+m+1
    have hn : k ≤ n := by unfold n;omega
    have hnm : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by unfold n;omega)
    have hp : 0 < (n:ℝ) := by unfold n;positivity
    have hx := (div_lt_iff₀ he).mp (hm.trans_le hnm)
    refine ⟨n,hn,?_⟩
    unfold Constant94a.OnlineAlg.worstRatio
    apply le_iSup₂_of_le (bad n) (best n)
    rw [EReal.coe_le_coe_iff,le_div_iff₀ hp]
    linarith only [hx,lower_cost n]
  induction h' : G.asymptoticRatio using EReal.rec with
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
theorem strict_lower :
    (((1569205600335347181:ℝ)/1000000000000000000:ℝ):EReal) < G.asymptoticRatio :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr rate_decimal) lower

theorem cannot_156 (C : ℝ) : ∃ I, (1.56:ℝ) * OPT I + C < (G.cost I:ℝ) :=
  no_additive (lt_trans (by norm_num) size_rate) C
end
end WU6.Blocked
