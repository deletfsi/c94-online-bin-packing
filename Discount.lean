module
-- WU. Assembly for the adapter. Both prices and the online cost refer to the same row.
public import SharpTransfer
public import Margin
public import Pairs

@[expose] public section


namespace WU6
open Classical C94 C94.Cert C94.Temporal C94.Temporal.Num
open C94.Temporal.Reduced C94.Temporal.Refinement
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 100000
attribute [local irreducible] propL bL resL records

def G : OnlineAlg := machine c94

theorem backing (hc : Coverage packets) (I : List Item) :
    ∃ w lo, Enough w lo ∧ 98/1000 ≤ lo false ∧ (c94.cost I:ℝ) ≤ weightOf w I + 7919 ∧
      ∀ B : List Item, load B ≤ 1 → weightOf w B ≤ Reduced.R := by
  let E := ((records.flat.map Record.row).map (·.y)).toFinset
  obtain ⟨t,htE,ht0,ht1,hs⟩ := v4_threshold tbl tbl_WF I E
  obtain ⟨r,hr,hi⟩ := cover linked htE ht0 ht1
  have hcut := breaks_verified hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hv := Tree.all_valid records_ok p hp
  have c : C94.Temporal.Cell p.row (mid p.row) t := {
    a := ⟨hv.valid.xt,hv.valid.ty⟩, b := hi, ht := lt_of_lt_of_le hv.valid.ty hv.high,
    hs := lt_of_lt_of_le hi.2 hv.high, cuts := hcut }
  obtain ⟨b,hb⟩ := c.transfer (which p hv) (chosen_open p hv)
  have hg := guards hp hv hi hb
  have hctrl := transport hb (chosen p hv)
  have hvalid := c.valid hv.valid
  have hknap : Knap (Menu.whole b) 1 (Menu.density b) 0 Reduced.R ∧
      Knap (Menu.gap b) p.row.y (Menu.density b) 1 Reduced.R := by
    rw [← c.gaps hb,← c.wholes hb,← c.densities hb]
    exact midpoint all_passed hc p hp hv
  refine ⟨Menu.W b,floorFn t p.row.w,charge_cycle hvalid b hg,?_,?_,
    (Menu.sound b hvalid ht0 ht1 hknap.1 hknap.2).2⟩
  · change (98:ℝ)/1000 ≤ smallFloor t p.row.w
    unfold smallFloor
    split_ifs <;> linarith [hvalid.w0]
  cases b with
  | none =>
    have hh := linked_accounting tbl tbl_WF tinyB_ge I t ht0 hs p.row hvalid
    change ((v4 tbl tbl_WF).cost I:ℝ) ≤ weightOf (C94.wt tbl t p.row) I + 7919
    rw [show tbl.L = 342 from rfl,Nat.card_Icc] at hh
    norm_num at hh
    linarith only [hh,c94_constant_le_8779]
  | some Y =>
    exact concrete I t hs p.row hvalid (Y.plan tbl tbl_WF) (Y.balanced tbl tbl_WF)
      (controlled_plan hctrl hvalid)

theorem discount (hc : Coverage packets) (I : List Item) :
    (G.cost I:ℝ) + (16519227:ℝ)/12500000 * count I ≤
      (1569206000001:ℝ)/1000000000000 * OPT I + 7964 := by
  obtain ⟨w,lo,he,_,ha,hp⟩ := backing hc (finalState c94 I).input
  have h := net c94 I he
  obtain ⟨P,⟨hfit,hperm⟩,hlen⟩ := OPT_spec I
  have hh : weightOf w I ≤ Reduced.R * OPT I := by
    rw [← weightOf_perm _ hperm, weightOf_flatten, ← hlen]
    have := List.sum_le_length_nsmul (P.map (weightOf w)) Reduced.R (by
      intro r hr;obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hr;exact hp b (hfit b hb))
    simpa [mul_comm] using this
  rw [G,num_bins]
  unfold gain at h
  change weightOf w I ≤ (1569206000001:ℝ)/1000000000000 * OPT I at hh
  linarith only [ha,h,hh]

theorem pair_bound (hc : Coverage packets) {n : ℕ} {J I : List Item}
    (h : Pairs n J) (hs : J.Sublist I) :
    (G.cost I:ℝ) + (5506409:ℝ)/375000000 * n ≤
      (1569206000001:ℝ)/1000000000000 * OPT I + 7964 + 490070401/375000000 := by
  have hc' : (n:ℝ) ≤ 90 * count I + 89 := by exact_mod_cast pair_count h hs
  linarith only [discount hc I,hc']

theorem targets (hc : Coverage packets) {n : ℕ} {J I : List Item}
    (h : Pairs n J) (hs : J.Sublist I) :
    (627 * OPT I ≤ 1000 * n → (G.cost I:ℝ) ≤ 1.56 * OPT I + 7966) ∧
    (OPT I ≤ n → (G.cost I:ℝ) ≤ (1554522242668:ℝ)/1000000000000 * OPT I + 7966) ∧
    (1308 * OPT I ≤ 1000 * n → (G.cost I:ℝ) ≤ 1.55 * OPT I + 7966) := by
  have h1 := pair_bound hc h hs
  have h2 := Nat.cast_nonneg (α:=ℝ) (OPT I)
  refine ⟨?_,?_,?_⟩
  · intro h3
    have h4 : (627:ℝ) * OPT I ≤ 1000 * n := by exact_mod_cast h3
    linarith
  · intro h3
    have h4 : (OPT I:ℝ) ≤ n := by exact_mod_cast h3
    linarith
  · intro h3
    have h4 : (1308:ℝ) * OPT I ≤ 1000 * n := by exact_mod_cast h3
    linarith
end
end WU6
