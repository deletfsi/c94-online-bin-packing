module
public import Lower41

@[expose] public section

namespace C94.Obstruction
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
def price (τ : Table) : Item → ℝ := wt τ (1/2) rp
/-- Any single feasible offline bin gives a lower bound, even with arbitrary arrival order. -/
theorem floor_for_patterns (τ : Table) (hτ : τ.WF) (B : List Item) (fit : load B ≤ 1)
    {n : Nat} {I : List Item} (hi : I.Perm (List.replicate n B).flatten) :
    OPT I ≤ n ∧ (n:ℝ) * weightOf (price τ) B ≤ ((v4 τ hτ).cost I:ℝ) + err τ := by
  constructor
  · have hp : IsPacking I (List.replicate n B) := by
      refine ⟨fun b hb => ?_,hi.symm⟩
      rw [(List.mem_replicate.mp hb).2];exact fit
    simpa using OPT_le hp
  · have hl : weightOf (price τ) I ≤ ((v4 τ hτ).cost I:ℝ) + err τ := positive_bound τ hτ I
    rw [weightOf_perm _ hi,weightOf_flatten,List.map_replicate,List.sum_replicate,nsmul_eq_mul] at hl
    exact hl
theorem necessary_additive (τ : Table) (hτ : τ.WF) (B : List Item) (fit : load B ≤ 1)
    {R C : ℝ} (hr : 0 ≤ R) (ha : (v4 τ hτ).AdditiveBound R C) :
    weightOf (price τ) B ≤ R := by
  by_contra! hn
  obtain ⟨n,h⟩ := exists_nat_gt ((C+err τ)/(weightOf (price τ) B - R))
  rw [div_lt_iff₀ (sub_pos.mpr hn)] at h
  let I := (List.replicate n B).flatten
  obtain ⟨ho,hc⟩ := floor_for_patterns τ hτ B fit (n:=n) (I:=I) (List.Perm.refl _)
  have hm := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr ho) hr
  linarith only [hm,hc,ha I,h]
/-- Limsup version. An additive competitive-ratio guarantee is not assumed. -/
theorem necessary_ratio (τ : Table) (hτ : τ.WF) (B : List Item) (fit : load B ≤ 1)
    (nonempty : 0 < load B) (hp : 0 ≤ weightOf (price τ) B) :
    ((weightOf (price τ) B:ℝ):EReal) ≤ (v4 τ hτ).asymptoticRatio := by
  let w := weightOf (price τ) B
  let A := v4 τ hτ
  have key : ∀ ε : ℝ, 0 < ε → ((w-ε:ℝ):EReal) ≤ A.asymptoticRatio := by
    intro ε he
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro k
    obtain ⟨n,hn⟩ := exists_nat_gt (max (k:ℝ) (err τ / ε) / load B)
    rw [div_lt_iff₀ nonempty,max_lt_iff] at hn
    let I := (List.replicate n B).flatten
    have hv : (n:ℝ)*load B ≤ OPT I := by
      have hh := volume_le_OPT I
      rw [show I = _ from (rfl : I = (List.replicate n B).flatten),load_flatten,
        List.map_replicate,List.sum_replicate,nsmul_eq_mul] at hh
      exact hh
    have hk := hn.1.trans_le hv
    have ho : (0:ℝ) < OPT I := lt_of_le_of_lt (Nat.cast_nonneg _) hk
    have hx := (div_lt_iff₀ he).mp (hn.2.trans_le hv)
    obtain ⟨hu,hc⟩ := floor_for_patterns τ hτ B fit (n:=n) (I:=I) (List.Perm.refl _)
    have hm := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hu) hp
    refine ⟨OPT I,Nat.cast_le (α:=ℝ) |>.mp hk.le,?_⟩
    unfold Constant94a.OnlineAlg.worstRatio
    refine le_iSup₂_of_le I (show OPT I = OPT I from rfl) ?_
    rw [EReal.coe_le_coe_iff, le_div_iff₀ ho]
    dsimp only [A,w]
    linarith only [hm,hc,hx]
  change (w:EReal) ≤ A.asymptoticRatio
  induction h' : A.asymptoticRatio using EReal.rec with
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
end
end C94.Obstruction
