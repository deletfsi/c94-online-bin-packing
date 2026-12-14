module
-- Soundness of the interval and dual checks on the submitted data.
public import C94.Numeric

@[expose] public section

namespace C94.Temporal.Num
open Classical Finset C94.Cert
noncomputable section
set_option maxHeartbeats 1500000
attribute [local irreducible] propL bL resL

def Record.row (p : Record) : RowParams :=
  ⟨val p.x,val p.y,val p.u,val p.v,val p.w,val p.f,if p.a = 0 then none else some p.a⟩

lemma dual_ok (p : Record) (hd : dual p.k p.x p.y p.u p.v p.w = true)
    (hi : Inside p.row (mid p.row)) :
    ∀ j, tbl.IsThr (mid p.row) j →
      1 ≤ (1 + tbl.d j) * p.row.u + (1 - tbl.d j) * p.row.w ∧
      1 ≤ tbl.d j * p.row.u + p.row.v ∧
      1 ≤ (1 - tbl.d j) * p.row.v + 2 * tbl.d j * p.row.u + tbl.d j * (1 - p.row.w) := by
  intro j hj
  have hlo : val p.x < mid p.row := hi.1
  have hhi : mid p.row < val p.y := hi.2
  unfold dual at hd
  split at hd
  · simp only [le_val,valT] at hd
    have h3 := tbl_WF.large_lo j hj.1 hj.2.1
    linarith [hj.2.2.1]
  · simp only [Bool.and_eq_true,Nat.ble_eq,le_val,plus_val,times_val,val1,val2,edge_val] at hd
    obtain ⟨⟨⟨⟨⟨⟨h2,hL⟩,h1⟩,h2'⟩,ha⟩,hb⟩,hc⟩ := hd
    have hthr : tbl.IsThr (mid p.row) p.k :=
      ⟨h2,hL,lt_of_le_of_lt h1 hlo,le_trans hhi.le h2'⟩
    have hij := isThr_unique tbl_WF hj hthr
    subst j
    rw [portion_val p.k h2 hL] at ha hb hc
    simp only [Record.row]; refine ⟨?_,?_,?_⟩ <;> linarith only [ha,hb,hc]

lemma anchor_ok (p : Record) (hd : anchor p.a p.x p.y = true) :
    ∀ j, p.row.anc = some j → 2 ≤ j ∧ j ≤ tbl.L ∧ p.row.y ≤ 1/3 ∧ 1-2*tbl.ub j ≤ p.row.x ∧
        tbl.b j < tbl.ancG p.row.y j ∧ tbl.ancG p.row.y j < tbl.ub j := by
  intro j hj
  simp only [Record.row] at hj
  unfold anchor at hd
  split at hd
  · rename_i he; simp [he] at hj
  · rename_i he; rw [ite_eq_right he] at hj
    have e := Option.some.inj hj; subst j
    simp only [Bool.and_eq_true,Nat.ble_eq,le_val,lt_val,plus_val,val1,valT,edge_val] at hd
    obtain ⟨⟨⟨⟨⟨h2,hL⟩,hy⟩,ha⟩,hb⟩,hc⟩ := hd
    refine ⟨h2,hL,hy,?_,?_,?_⟩ <;> simp only [Record.row,Table.ub,Table.ancG] <;> linarith

structure Valid (p : Record) : Prop where
  lt : p.row.x < p.row.y
  high : p.row.y ≤ 1/2
  valid : RowValid tbl (mid p.row) p.row
  extra : p.active = true → p.row.y ≤ 349/1000 ∧ 11/20 ≤ p.row.w ∧
    p.row.w + 7686/50000 + p.row.v-p.row.u ≤ 1 ∧ p.row.anc = none

theorem valid_of_check {p : Record} (h : p.ok = true) : Valid p := by
  simp only [Record.ok,Bool.and_eq_true,lt_val,le_val,val1,valH] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlt,hhi⟩,huv⟩,hv⟩,hw⟩,hf⟩,hd⟩,ha⟩,hc⟩ := h
  have hi : Inside p.row (mid p.row) := by
    unfold Inside mid
    change val p.x < (val p.x + val p.y)/2 ∧ (val p.x + val p.y)/2 < val p.y
    constructor <;> linarith
  refine ⟨hlt,hhi,⟨hi.1,hi.2,val_nn _,huv,hv,val_nn _,hw,hf,dual_ok p hd hi,anchor_ok p ha⟩,?_⟩
  intro he
  rw [ite_eq_left he] at hc
  simp only [Bool.and_eq_true,le_val,plus_val,val1,Nat.beq_eq] at hc
  have h1 : val (349,999) = 349/1000 := by norm_num [val]
  have h2 : val (11,19) = 11/20 := by norm_num [val]
  have h3 : val (7686,49999) = 7686/50000 := by norm_num [val]
  rw [h1,h2,h3] at hc
  obtain ⟨⟨⟨hy,hg⟩,ha⟩,hz⟩ := hc
  refine ⟨hy,hg,?_,?_⟩
  · simp only [Record.row]; linarith only [hz]
  · simp [Record.row,ha]

def which (p : Record) (h : Valid p) : Menu.Choice (mid p.row) p.row :=
  if he : p.active then
    some (Grid.ten h.valid (h.extra he).1 (h.extra he).2.1 (h.extra he).2.2.1 (h.extra he).2.2.2)
  else none

theorem chosen_open (p : Record) (h : Valid p) : Cell.OpenGrid (which p h) := by
  intro G he b hb
  unfold which at he
  split at he
  · rename_i hp
    have := Option.some.inj he
    subst G
    exact le_trans (h.extra hp).1 (Grid.markers_bounds b hb).1.le
  · cases he

def Tree.flat : Tree → List Record
  | .nil => []
  | .node l p r => l.flat ++ p :: r.flat

theorem Tree.all_valid {a : Tree} {x y : F} (h : a.ok x y = true) :
    ∀ p ∈ a.flat, Valid p := by
  induction a generalizing x y with
  | nil => simp [Tree.flat]
  | node l p r ih1 ih2 =>
    simp only [Tree.ok,Bool.and_eq_true] at h
    intro b hb
    simp only [Tree.flat,List.mem_append,List.mem_cons] at hb
    rcases hb with hb|rfl|hb
    · exact ih1 h.1.2 _ hb
    · exact valid_of_check h.1.1
    · exact ih2 h.2 _ hb

theorem Tree.chain {a : Tree} {x y : F} (h : a.ok x y = true)
    {rest : List RowParams} (hr : Chain (val y) rest) :
    Chain (val x) (a.flat.map Record.row ++ rest) := by
  induction a generalizing x y rest with
  | nil =>
    have he := eq_val.mp h
    rw [he]; exact hr
  | node l p r ih1 ih2 =>
    simp only [Tree.ok,Bool.and_eq_true] at h
    rw [Tree.flat,List.map_append,List.append_assoc,List.map_cons,List.cons_append]
    exact ih1 h.1.2 ⟨rfl,ih2 h.2 hr⟩

end
end C94.Temporal.Num
