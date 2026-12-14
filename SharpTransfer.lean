module
-- WU, v4.1. Refinement of C94.Cells, C94.Link and C94.Reduction.
-- The original 3,000-row certificate and every algorithm transition are unchanged.
public import SharpAccounting
public import C94.ReducedResult
public import FinePrice

@[expose] public section


namespace C94.Temporal.Refinement
open Classical C94.Cert Num Reduced
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
attribute [local irreducible] propL bL resL records
variable {t s : ℝ} {r : RowParams}

/-- The active midpoints use exactly the ten markers of v4. Preserve this
    information when extending the proof to a whole real interval. -/
def Controlled (a : Menu.Choice t r) : Prop :=
  ∀ G, a = some G → G.Q = Grid.markers ∧ G.g = 11/20 ∧
    r.y ≤ 349/1000 ∧ 11/20 ≤ r.w

theorem chosen (p : Record) (h : Valid p) : Controlled (which p h) := by
  intro G he
  unfold which at he
  split at he
  · rename_i hx
    have he' := Option.some.inj he
    subst G
    exact ⟨rfl,rfl,(h.extra hx).1,(h.extra hx).2.1⟩
  · cases he

theorem transport {a : Menu.Choice t r} {b : Menu.Choice s r}
    (hab : Cell.Related a b) (h : Controlled a) : Controlled b := by
  cases hab with
  | basic => intro G he; cases he
  | active G H hq hg =>
    intro X he
    have := Option.some.inj he
    subst X
    obtain ⟨hq',hg',rest⟩ := h G rfl
    exact ⟨hq.symm.trans hq',hg.symm.trans hg',rest⟩

theorem controlled_plan {G : Grid t r} (h : Controlled (some G))
    (hv : RowValid tbl t r) : Active (G.plan tbl tbl_WF) := by
  obtain ⟨hq,hg,hy,hw⟩ := h G rfl
  refine ⟨hv.ty.le.trans hy,hw,?_,?_⟩
  · intro i
    let P := pool tbl tbl_WF i
    have hp : G.pick P ∈ Grid.markers := hq ▸ (G.pick_spec P).1
    have hb := (Grid.markers_bounds _ hp).2.2.2.2.2
    change (if i = 0 then (0:ℝ) else G.cut P) ≤ 7686/50000
    split
    · norm_num
    · exact (G.cut_spec P).2.1.trans hb
  · intro i
    change (if i = 0 then (0:ℝ) else G.g) ≤ 11/20
    rw [hg]; split <;> norm_num

theorem midpoint {bs : List Parcel} (hbs : bs.all Parcel.fine = true)
    (hc : Coverage bs) (p : Record) (hp : p ∈ records.flat) (hv : Valid p) :
    Knap (Menu.whole (which p hv)) 1 (Menu.density (which p hv)) 0 rate41 ∧
    Knap (Menu.gap (which p hv)) p.row.y (Menu.density (which p hv)) 1 rate41 := by
  obtain ⟨b,hb,hy,hw,hg⟩ := hc p hp
  have h := List.all_eq_true.mp hbs b hb
  rw [Parcel.fine,Bool.and_eq_true] at h
  constructor
  · simpa only [Nat.cast_one,div_one,Nat.cast_zero] using lift41 _ _ _ 1 1 0 (by omega) h.1 hw
  · have he : p.row.y = val b.y := congrArg val hy
    rw [he]
    simpa only [val,Nat.cast_one,Nat.cast_add] using
      lift41 _ _ _ b.y.1 (b.y.2+1) 1 (by omega) h.2 hg

theorem real_row {bs : List Parcel} (hbs : bs.all Parcel.fine = true)
    (hc : Coverage bs) (hr : r ∈ records.flat.map Record.row)
    (hi : Inside r t) :
    RowValid tbl t r ∧ ∃ b : Menu.Choice t r, Controlled b ∧
      Knap (Menu.whole b) 1 (Menu.density b) 0 rate41 ∧
      Knap (Menu.gap b) r.y (Menu.density b) 1 rate41 := by
  have hcut := breaks_verified hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have hv := Tree.all_valid records_ok p hp
  have c : Cell p.row (mid p.row) t := {
    a := ⟨hv.valid.xt,hv.valid.ty⟩, b := hi, ht := lt_of_lt_of_le hv.valid.ty hv.high,
    hs := lt_of_lt_of_le hi.2 hv.high, cuts := hcut }
  obtain ⟨b,hb⟩ := c.transfer (which p hv) (chosen_open p hv)
  refine ⟨c.valid hv.valid,b,transport hb (chosen p hv),?_⟩
  rw [← c.gaps hb,← c.wholes hb,← c.densities hb]
  exact midpoint hbs hc p hp hv

theorem prices {bs : List Parcel} (hbs : bs.all Parcel.fine = true) (hc : Coverage bs)
    (I : List Item) :
    ∃ W : Item → ℝ, (c94.cost I:ℝ) ≤ weightOf W I + 8778 ∧
      ∀ B : List Item, load B ≤ 1 → weightOf W B ≤ rate41 := by
  let E := ((records.flat.map Record.row).map (·.y)).toFinset
  obtain ⟨t,htE,ht0,ht1,hs⟩ := v4_threshold tbl tbl_WF I E
  obtain ⟨r,hr,hi⟩ := cover linked htE ht0 ht1
  obtain ⟨hv,a,hctrl,hw,hg⟩ := real_row hbs hc hr hi
  refine ⟨Menu.W a,?_,(Menu.sound a hv ht0 ht1 hw hg).2⟩
  cases a with
  | none =>
    have hh := v4_accounting tbl tbl_WF tinyB_ge I t ht0 hs r hv
    change ((v4 tbl tbl_WF).cost I:ℝ) ≤ weightOf (C94.wt tbl t r) I + 8778
    linarith only [hh,c94_constant_le_8778]
  | some G =>
    exact concrete I t hs r hv (G.plan tbl tbl_WF) (G.balanced tbl tbl_WF)
      (controlled_plan hctrl hv)

theorem from_coverage_sharp (haudit : packets.all Parcel.fine = true)
    (hc : Coverage packets) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound rate41 8778 ∧
      c94.asymptoticRatio ≤ (rate41:EReal) := by
  choose W ha hb using prices haudit hc
  exact weighting_master c94 c94_feasible rate41 8778 W ha hb

end
end C94.Temporal.Refinement
