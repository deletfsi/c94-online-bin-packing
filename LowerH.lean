module
public import NestFail

@[expose] public section

namespace WUChannel.Slots.Early
open Classical C94 C94.Cert C94.Six
open C94.Obstruction (positive_bound err money)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 19000

def loss : ℝ := |money x1 + money x342 - money (WU6.fake .u)|
lemma bounded_loss (n : ℕ) :
    weightOf money (bad (n+1)) ≤ weightOf money (WU6.Blocked.run (rest n)).input + loss := by
  rw [virtual_bad,bad,pre,cut,List.replicate_succ,List.replicate_succ]
  simp only [sum_app,sum_cons,show weightOf money [] = 0 from rfl,loss]
  linarith only [le_abs_self (money x1 + money x342 - money (WU6.fake .u))]

lemma keep_core (n : ℕ) :
    c94.cost (WU6.Blocked.run (rest n)).input ≤ alg.cost (bad (n+1)) := by
  rw [←WU6.num_bins]
  change WU6.G.cost (rest n) ≤ (showBins (alg.run (bad (n+1)))).length
  rw [run_bad]
  simp [showBins,shown,Constant94a.OnlineAlg.cost]

theorem lower_cost (n : ℕ) :
    rate * n ≤ (alg.cost (bad n):ℝ) + (err tbl + loss) := by
  cases n with
  | zero =>
    have h : (0:ℝ) ≤ ((c94.cost []:ℕ):ℝ) + err tbl := positive_bound tbl tbl_WF []
    change (0:ℝ) ≤ ↑(alg.cost (bad 0)) + err tbl at h
    rw [Nat.cast_zero,mul_zero]
    linarith only [h,show 0 ≤ loss from abs_nonneg _]
  | succ n =>
    have hp : weightOf money (WU6.Blocked.run (rest n)).input ≤
        (c94.cost (WU6.Blocked.run (rest n)).input:ℝ) + err tbl :=
      positive_bound tbl tbl_WF _
    have hl := bounded_loss n
    rw [weightOf_perm money (perm (n+1)),copy_weight] at hl
    have hm := mul_le_mul_of_nonneg_left expensive (Nat.cast_nonneg (α:=ℝ) (n+1))
    have ht : (c94.cost (WU6.Blocked.run (rest n)).input:ℝ) ≤ (alg.cost (bad (n+1)):ℝ) :=
      by exact_mod_cast keep_core n
    linarith only [hm,hl,hp,ht]
theorem no_additive {r : ℝ} (hr : r < rate) (C : ℝ) :
    ∃ I, r * OPT I + C < (alg.cost I:ℝ) := by
  have hp := sub_pos.mpr hr
  obtain ⟨n,hn⟩ := exists_nat_gt ((C+(err tbl + loss))/(rate-r))
  rw [div_lt_iff₀ hp] at hn
  refine ⟨bad n,?_⟩
  rw [best]
  linarith only [hn,lower_cost n]
theorem lower : (rate : EReal) ≤ alg.asymptoticRatio := by
  have key : ∀ ε : ℝ, 0 < ε → ((rate-ε:ℝ):EReal) ≤ alg.asymptoticRatio := by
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
  induction h' : alg.asymptoticRatio using EReal.rec with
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
    (((1569205600335347181:ℝ)/1000000000000000000:ℝ):EReal) < alg.asymptoticRatio :=
  lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr rate_decimal) lower

theorem cannot_156 (C : ℝ) : ∃ I, (1.56:ℝ) * OPT I + C < (alg.cost I:ℝ) :=
  no_additive (lt_trans (by norm_num) size_rate) C
end
end WUChannel.Slots.Early
