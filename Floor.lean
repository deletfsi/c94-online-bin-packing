module
-- The small-pool census is adapted from C94/Pools.lean (Apache 2.0).
-- Here the inequality is reversed to obtain an obstruction on the machine.
public import C94.FinalCheck

@[expose] public section

namespace C94.Obstruction
open Classical Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
def rp : RowParams := ⟨0,0,0,0,1,0,none⟩
def excess (τ : Table) (v : Cont × Bool) :=
  contW τ (1/2) rp v.1 - chargeOf (1/2) 1 v.1.res
lemma indicator (x : ℝ) : chargeOf (1/2) 1 x = if 1/2 < x then 1 else 0 := by
  unfold chargeOf
  split_ifs <;> linarith
def errS (τ : Table) (j : Nat) : ℝ :=
  ∑ i ∈ τ.stypes j, (τ.zS (1/2) 1 j * i + 1 - τ.rS (1/2) 1 j i)
theorem reverse_pool (S : Finset Nat) (α n r : Nat → ℝ)
    (hi : ∀ i ∈ S, 1 ≤ i) (ha : ∀ i ∈ S, 0 ≤ α i) (h1 : ∑ i ∈ S, α i = 1)
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1)
    (hne : ∀ i ∈ S, n i - α i * (∑ k ∈ S, n k) ≤ 1)
    {N : ℝ} (hN : N ≤ ∑ i ∈ S, n i*i) :
    let z := (∑ i ∈ S, α i * r i) / ∑ i ∈ S, (i:ℝ) * α i
    z*N - (∑ i ∈ S, n i*r i) ≤ ∑ i ∈ S, (z*i + 1 - r i) := by
  let z := (∑ i ∈ S, α i * r i) / ∑ i ∈ S, (i:ℝ) * α i
  have hp : 0 < ∑ i ∈ S, (i:ℝ) * α i := by
    apply lt_of_lt_of_le zero_lt_one
    conv_lhs => rw [←h1]
    exact Finset.sum_le_sum fun i h => le_mul_of_one_le_left (ha i h) (by exact_mod_cast hi i h)
  have hz : 0 ≤ z := div_nonneg (Finset.sum_nonneg fun i h =>
    mul_nonneg (ha i h) (hr i h).1) hp.le
  have hze : z * (∑ i ∈ S, (i:ℝ) * α i) = ∑ i ∈ S, α i * r i := div_mul_cancel₀ _ hp.ne'
  have hh : ∑ i ∈ S, (z*i + 1 - r i) * (n i - α i * (∑ k ∈ S, n k)) ≤
      ∑ i ∈ S, (z*i + 1 - r i) := Finset.sum_le_sum fun i h =>
    mul_le_of_le_one_right (by linarith [(hr i h).2,mul_nonneg hz (Nat.cast_nonneg (α:=ℝ) i)]) (hne i h)
  have eqn : ∑ i ∈ S, (z*i + 1 - r i) * (n i - α i * (∑ k ∈ S, n k)) =
      z * (∑ i ∈ S, n i*i) - (∑ i ∈ S, n i*r i) +
      (∑ i ∈ S, (n i - α i * ∑ k ∈ S, n k)) -
      (z*(∑ i ∈ S, (i:ℝ)*α i) - (∑ i ∈ S, α i*r i)) * (∑ k ∈ S, n k) := by
    generalize ∑ k ∈ S, n k = nt
    simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [eqn,hze,sum_dev_eq_zero S α n h1,sub_self,zero_mul,sub_zero,add_zero] at hh
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hN hz) le_rfl) hh
lemma small {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s)
    {j : ℕ} (hjL : τ.L < j) (hjM : j ≤ τ.M) :
    (s.views.map (fun v => if v.1.kind.isSmJ j then excess τ v else 0)).sum ≤ errS τ j := by
  let t : ℝ := 1/2
  set S := τ.stypes j
  have hS : S.Nonempty := hτ.stypes_ne j hjL hjM
  set n : ℕ → ℝ := fun i => (cenN (cSm j i) s : ℝ) with hn
  set r : ℕ → ℝ := τ.rS t rp.w j with hr
  -- container facts
  have hfact : ∀ v ∈ s.views, v.1.kind.isSmJ j = true → ∃ i ∈ S, v.1.kind = Kind.small j i ∧
      v.1.res = i * τ.ub j ∧ 1 ≤ v.1.items.length ∧ v.1.items.length ≤ i ∧
      (∀ y ∈ v.1.items, τ.b j < y.size ∧ y.size ≤ τ.ub j) ∧ 2 ≤ j := by
    intro v hv hj
    have hok := views_contOK h.inv hv
    have hX := (h.acc.vok v hv).1
    unfold ContOK at hok; unfold ContX at hX
    cases hk : v.1.kind <;> rw [hk] at hj hok hX <;> simp at hj
    rename_i j' i; subst hj
    obtain ⟨-, -, hi, hres, hlen, hy⟩ := hok
    obtain ⟨hj2, hy', hne⟩ := hX
    refine ⟨i, hi, rfl, hres, ?_, hlen, fun y hy0 => ⟨hy' y hy0, hy y hy0⟩, hj2⟩
    cases hl : v.1.items with
    | nil => exact absurd hl hne
    | cons a l => simp
  have hnone : ∀ v ∈ s.views, v.1.kind.isSmJ j = false → ∀ i, cSm j i v = 0 := by
    intro v hv hj i
    rcases v with ⟨c, b⟩
    cases hk : c.kind <;> simp_all
  -- charge
  have hch : (s.views.map (fun v => if v.1.kind.isSmJ j then chargeOf t rp.w v.1.res else 0)).sum =
      ∑ i ∈ S, n i * r i := by
    apply type_sum S (cSm j) _ r
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, hi₀, hk, hres, -⟩ := hfact v hv hj
      rw [ite_eq_left hj, hres]
      rcases v with ⟨c, b⟩
      simp only at hk ⊢
      simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and]
      rw [Finset.sum_eq_single i₀]
      · simp [r, Table.rS]
      · intro i _ hne; simp [Ne.symm hne]
      · intro hn; exact absurd hi₀ hn
    · rw [ite_eq_right hj]
      simp [hnone v hv (by simpa using hj)]
  -- weight
  set N : ℝ := (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.items.length : ℝ) else 0)).sum
  have hW : (s.views.map (fun v => if v.1.kind.isSmJ j then contW τ t rp v.1 else 0)).sum =
      τ.zS t rp.w j * N := by
    rw [← list_sum_mul]
    apply list_sum_congr
    intro v hv
    by_cases hj : v.1.kind.isSmJ j = true
    · obtain ⟨i₀, -, -, -, -, -, hy, hj2⟩ := hfact v hv hj
      rw [ite_eq_left hj, ite_eq_left hj]
      unfold contW
      rw [weightOf_const (c := τ.zS t rp.w j) (fun y hy0 =>
        hτ.wt_small t rp hj2 hjL hjM (hy y hy0).1 (hy y hy0).2)]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj]; ring
  have hn' : N ≤ ∑ i ∈ S, n i*i := by
    have htyp : (s.views.map (fun v => if v.1.kind.isSmJ j then (v.1.kind.typ : ℝ) else 0)).sum =
        ∑ i ∈ S, n i * i := by
      apply type_sum S (cSm j) _ (fun i => (i : ℝ))
      intro v hv
      by_cases hj : v.1.kind.isSmJ j = true
      · obtain ⟨i₀, hi₀, hk, -⟩ := hfact v hv hj
        rw [ite_eq_left hj]
        rcases v with ⟨c, b⟩
        simp only at hk ⊢
        simp only [cSm_mk, hk, Kind.isSm_small, beq_self_eq_true, Bool.true_and, Kind.typ_small]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hi₀ hn
      · rw [ite_eq_right hj]; simp [hnone v hv (by simpa using hj)]
    rw [←htyp]
    apply list_sum_le
    intro v hv
    split
    · rename_i hj
      obtain ⟨i,_,hk,_,_,hl,_⟩ := hfact v hv hj
      rw [hk,Kind.typ_small];exact_mod_cast hl
    · exact le_rfl
  have he : ∀ i ∈ S, n i - τ.salpha j i * (∑ k ∈ S, n k) ≤ 1 := by
    intro i hi
    have := h.quota.qs j hjL hjM i hi
    simp only [n, ← h.acc.ctr.nS]; linarith
  have hd := reverse_pool S (τ.salpha j) n r (fun i hi => (hτ.stypes_ok j hjL hjM i hi).1)
     (fun i _ => hτ.salpha_nonneg j i) (hτ.salpha_sum j hjL hjM)
     (fun i _ => ⟨chargeOf_nonneg (show 0 ≤ rp.w from zero_le_one) le_rfl,
       chargeOf_le_one (show 0 ≤ rp.w from zero_le_one) le_rfl⟩) he hn'
  change (s.views.map (fun v => if v.1.kind.isSmJ j then contW τ t rp v.1 -
    chargeOf t rp.w v.1.res else 0)).sum ≤ _
  rw [list_sum_congr (fun v _ => ite_sub_ite _ _ _),list_sum_sub,hW,hch]
  exact hd
lemma bigAvg {τ : Table} (hτ : τ.WF) {j : Nat} (h2 : 2 ≤ j) (hl : j ≤ τ.L) :
    τ.zL (1/2) 1 j = τ.d j / (1+τ.d j) := by
  have hu := hτ.ub_le_half h2 (hl.trans hτ.L_le)
  have hb := hτ.large_lo j h2 hl
  have hd := hτ.b_anti (show j-1 ≤ j by omega) (hl.trans hτ.L_le)
  have hm : 1/2 < 2 * τ.ub j := by unfold Table.ub;linarith
  simp only [Table.zL,Table.r1,Table.r2,indicator,not_lt.mpr hu,ite_false,hm,ite_true,
    mul_zero,mul_one,zero_add]
lemma large {τ : Table} (hτ : τ.WF) {s : State} (h : Reach τ s)
    {j : Nat} (h2 : 2 ≤ j) (hl : j ≤ τ.L) :
    (s.views.map (fun v => if v.1.kind.isL j then excess τ v else 0)).sum ≤ 2 := by
  let a := τ.d j / (1+τ.d j)
  have hd := hτ.d_pos j
  have h0 : 0 ≤ a := by unfold a; positivity
  have hW (x : Item) (hb : τ.b j < x.size) (hu : x.size ≤ τ.ub j) :
      wt τ (1/2) rp x ≤ a := by
    rw [hτ.wt_large (1/2) rp h2 hl hb hu]
    change (if τ.IsThr (1/2) j then (if x.size ≤ 1/2 then (0:ℝ) else 0) else
      if (none:Option Nat) = some j then _ else τ.zL (1/2) 1 j) ≤ a
    simp only [ite_self,reduceCtorEq,ite_false,bigAvg hτ h2 hl]
    split <;> first | exact h0 | exact le_rfl
  have pt (v : Cont × Bool) (hv : v ∈ s.views) :
      (if v.1.kind.isL j then excess τ v else 0) ≤
      a * (cL j v:ℝ) + (a-1) * (cP j v:ℝ) := by
    by_cases hj : v.1.kind.isL j = true
    · obtain ⟨_,_,hy,hs⟩ := large_fact h hv hj
      have hw : contW τ (1/2) rp v.1 ≤ v.1.items.length*a := by
        rw [← weightOf_const (f:=fun _ => a) (l:=v.1.items) (fun _ _ => rfl)]
        exact list_sum_le fun x hx => hW x (hy x hx).1 (hy x hx).2
      simp only [hj,ite_true,excess,cL,cP,indicator]
      rcases hs with ⟨b,hk,x,he,hr⟩|⟨b,hk,_,hr⟩
      · rw [he] at hw
        simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,one_mul] at hw
        have hh := chargeOf_nonneg (t:=1/2) (V:=v.1.res) (show (0:ℝ) ≤ 1 by norm_num) le_rfl
        rw [indicator] at hh
        simp only [hk,Kind.isP_single,Bool.toNat_false,Bool.toNat_true,Nat.cast_one,Nat.cast_zero,
          mul_zero,add_zero,mul_one]
        linarith
      · have hx := (h.acc.vok v hv).1
        rw [ContX,hk] at hx
        have he : v.1.items.length ≤ 2 := by rw [hx.2.2];split <;>decide
        have hu : (v.1.items.length:ℝ) ≤ 2 := by exact_mod_cast he
        simp only [hk,Kind.isP_pair,beq_self_eq_true,Bool.toNat_true,Nat.cast_one,mul_one,
          show 1/2 < v.1.res by linarith,ite_true]
        linarith [mul_le_mul_of_nonneg_right hu h0]
    · have hp : v.1.kind.isP j = false := by cases hvk : v.1.kind <;> simp_all only
          [Kind.isL_pair,Kind.isP_pair,Kind.isP_huge,Kind.isP_single,Kind.isP_small,Kind.isP_tiny,
           Bool.not_eq_true]
      simp [hj,cL,cP,hp]
  have hh := list_sum_le pt
  rw [list_sum_add,list_sum_mul,list_sum_mul,←cenN_real,←cenN_real,← h.acc.ctr.nL,← h.acc.ctr.pL] at hh
  apply hh.trans
  have hq := (h.quota.ql j).2
  unfold a
  field_simp
  linarith
lemma binCap {τ : Table} {B : Bin} (h : BinOK τ B) :
    (B.views.map (fun v => chargeOf (1/2) 1 v.1.res)).sum ≤ 1 := by
  cases he : B.partner with
  | none => simpa [Bin.views,he] using chargeOf_le_one (t:=1/2) (V:=B.main.res) (show (0:ℝ) ≤ 1 by norm_num) le_rfl
  | some b =>
    have heq := (h.2.2 b he).2.2.1
    simp only [Bin.views,he,Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,indicator,heq]
    split_ifs <;> norm_num
def err (τ : Table) : ℝ :=
  (∑ _j ∈ Icc 2 τ.L, (2:ℝ)) + ∑ j ∈ Ioc τ.L τ.M, errS τ j
theorem positive_bound (τ : Table) (hτ : τ.WF) (I : List Item) :
    weightOf (wt τ (1/2) rp) I ≤ ((v4 τ hτ).cost I:ℝ) + err τ := by
  let s := (v4 τ hτ).run I
  have h : Reach τ s := v4_reach τ hτ I
  have hh : (s.views.map (fun v => if v.1.kind.isH then excess τ v else 0)).sum ≤ 0 := by
    have he (v : Cont × Bool) (hv : v ∈ s.views) :
        (if v.1.kind.isH then excess τ v else 0) = 0 := by
      split
      · rename_i hi
        have hok := views_contOK h.inv hv
        have hk : v.1.kind = Kind.huge := by cases h' : v.1.kind <;> simp_all only [Kind.isH,Bool.false_eq_true]
        rw [ContOK,hk] at hok
        obtain ⟨x,he,hr,hx⟩ := hok
        rw [excess,contW,he,hr]
        simp only [weightOf,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,wt,
          ite_eq_left hx]
        exact sub_self _
      · rfl
    rw [list_sum_congr he];simp
  have ht : ∑ k ∈ Icc 1 τ.nb, (s.views.map (fun v =>
      if v.1.kind.isTiK k then excess τ v else 0)).sum ≤ 0 := by
    apply Finset.sum_nonpos
    intro k hk
    have he (v : Cont × Bool) (hv : v ∈ s.views) : 0 ≤
        -(if v.1.kind.isTiK k then excess τ v else 0) := by
      split
      · rename_i hj
        have hok := views_contOK h.inv hv
        unfold ContOK at hok
        cases he : v.1.kind <;> rw [he] at hj hok <;> simp at hj
        obtain ⟨h1,h2,_,_,hy,_⟩ := hok
        have hz : contW τ (1/2) rp v.1 = 0 := by
          unfold contW
          rw [weightOf_const (c:=(0:ℝ)) (fun x hx => by
            rw [hτ.wt_tiny _ _ h1 h2 (hy x hx).2]
            simp [rp]),mul_zero]
        rw [excess,hz,zero_sub,neg_neg]
        exact chargeOf_nonneg zero_le_one le_rfl
      · simp
    have hpt (v : Cont × Bool) (hv : v ∈ s.views) := neg_nonneg.mp (he v hv)
    simpa using list_sum_le (g:=fun _ => (0:ℝ)) hpt
  have hsum : (s.views.map (excess τ)).sum ≤ err τ := by
    rw [pool_decomp h,err]
    have ha := Finset.sum_le_sum (s:=Icc 2 τ.L)
      (fun j hj => large hτ h (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)
    have hb := Finset.sum_le_sum (s:=Ioc τ.L τ.M)
      (fun j hj => small hτ h (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2)
    exact le_trans (add_le_add (add_le_add (add_le_add hh ha) hb) ht) (by simp)
  have hc : (s.views.map (fun v => chargeOf (1/2) 1 v.1.res)).sum ≤ (s.bins.length:ℝ) := by
    unfold State.views
    rw [sum_bins_views]
    simpa using list_sum_le (l:=s.bins) (g:=fun _ => (1:ℝ)) (fun B hB => binCap (h.inv.ok B hB))
  unfold excess at hsum
  rw [list_sum_sub] at hsum
  rw [weight_views,cost_eq]
  change (s.views.map (fun v => contW τ (1/2) rp v.1)).sum ≤ (s.bins.length:ℝ) + err τ
  linarith only [hsum,hc]
end
end C94.Obstruction
