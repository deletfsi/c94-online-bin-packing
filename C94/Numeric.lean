module
-- Exact arithmetic for nonnegative rational row data, n/(b+1).
public import C94.Cells

@[expose] public section

namespace C94.Temporal.Num
open Classical Finset C94.Cert
set_option maxHeartbeats 800000
abbrev F := ℕ × ℕ
def ofRaw (p : ℕ × ℕ) : F := if p.2 = 0 then (0,0) else (p.1,p.2-1)
def plus (a b : F) : F := (a.1*(b.2+1)+b.1*(a.2+1),(a.2+1)*(b.2+1)-1)
def times (a b : F) : F := (a.1*b.1,(a.2+1)*(b.2+1)-1)
def le (a b : F) := Nat.ble (a.1*(b.2+1)) (b.1*(a.2+1))
def lt (a b : F) := Nat.blt (a.1*(b.2+1)) (b.1*(a.2+1))
def eq (a b : F) := Nat.beq (a.1*(b.2+1)) (b.1*(a.2+1))
def edge (j : ℕ) := ofRaw (bL.getD j (0,1))
def portion (j : ℕ) := (((classRow j).2.find? (fun e => decide (e.1 = 2))).map
    (fun e => ofRaw (e.2.1,e.2.2.1))).getD (0,0)
structure Record where
  x : F
  y : F
  u : F
  v : F
  w : F
  f : F
  k : ℕ
  a : ℕ
  active : Bool

def dual (k : ℕ) (x y u v w : F) : Bool :=
  if k = 0 then le y (1,2)
  else
    let d := portion k
    Nat.ble 2 k && Nat.ble k 342 && le (edge k) x && le y (edge (k-1)) &&
    le (plus (1,0) (times d w)) (plus (times (plus (1,0) d) u) w) &&
    le (1,0) (plus (times d u) v) &&
    le (plus (plus (1,0) (times d v)) (times d w))
      (plus (plus v (times (times (2,0) d) u)) d)
def anchor (a : ℕ) (x y : F) : Bool :=
  if a = 0 then true else
    let h := edge (a-1)
    Nat.ble 2 a && Nat.ble a 342 && le y (1,2) &&
    le (1,0) (plus (plus h h) x) && lt (plus (plus (edge a) h) y) (1,0) &&
    lt (1,0) (plus (plus h h) y)
def Record.ok (p : Record) : Bool :=
  lt p.x p.y && le p.y (1,1) && le p.u p.v && le p.v (1,0) &&
    le p.w (1,0) && le (1,0) p.f && dual p.k p.x p.y p.u p.v p.w &&
    anchor p.a p.x p.y &&
    (if p.active then
      le p.y (349,999) && le (11,19) p.w && Nat.beq p.a 0 &&
      le (plus (plus p.w (7686,49999)) p.v) (plus (1,0) p.u)
    else true)
inductive Tree
  | nil
  | node (l : Tree) (p : Record) (r : Tree)
def Tree.ok : Tree → F → F → Bool
  | .nil,x,y => eq x y
  | .node l p r,x,y => p.ok && l.ok x p.x && r.ok p.y y
def Tree.size : Tree → ℕ
  | .nil => 0
  | .node l _ r => l.size + 1 + r.size

noncomputable section
def val (p : F) : ℝ := (p.1 : ℝ) / (↑p.2+1)
@[simp] theorem raw_val (p : ℕ × ℕ) : val (ofRaw p) = q p := by
  unfold ofRaw val q
  by_cases h : p.2 = 0
  · simp [h]
  · simp only [ite_eq_right h]
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel (by omega)]
@[simp] theorem edge_val (j : ℕ) : val (edge j) = tbl.b j := raw_val _
@[simp] theorem portion_val (j : ℕ) (h2 : 2 ≤ j) (hm : j ≤ 342) : val (portion j) = tbl.d j := by
  show _ = if 2 ≤ j ∧ j ≤ 342 then lookup (classRow j).2 2 else 1
  rw [ite_eq_left ⟨h2,hm⟩]
  unfold portion lookup
  cases (classRow j).2.find? (fun e => decide (e.1 = 2)) with
  | none => simp [val]
  | some e => simp
lemma val_nn (p : F) : 0 ≤ val p := by unfold val; positivity

@[simp] theorem plus_val (a b : F) : val (plus a b) = val a + val b := by
  have hn : 1 ≤ (a.2+1)*(b.2+1) := Nat.succ_le_of_lt (by positivity)
  unfold val plus
  simp only [← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel hn]
  push_cast
  field_simp
@[simp] theorem times_val (a b : F) : val (times a b) = val a * val b := by
  have hn : 1 ≤ (a.2+1)*(b.2+1) := Nat.succ_le_of_lt (by positivity)
  unfold val times
  simp only [← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel hn]
  push_cast
  exact (div_mul_div_comm _ _ _ _).symm
@[simp] theorem le_val {a b : F} : le a b = true ↔ val a ≤ val b := by
  unfold le val
  rw [Nat.ble_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
@[simp] theorem lt_val {a b : F} : lt a b = true ↔ val a < val b := by
  unfold lt val
  rw [Nat.blt_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast
@[simp] theorem eq_val {a b : F} : eq a b = true ↔ val a = val b := by
  unfold eq val
  rw [Nat.beq_eq,div_eq_div_iff (by positivity) (by positivity)]
  norm_cast
@[simp] lemma val0 : val (0,0) = 0 := by norm_num [val]
@[simp] lemma val1 : val (1,0) = 1 := by norm_num [val]
@[simp] lemma val2 : val (2,0) = 2 := by norm_num [val]
@[simp] lemma valH : val (1,1) = 1/2 := by norm_num [val]
@[simp] lemma valT : val (1,2) = 1/3 := by norm_num [val]

end
end C94.Temporal.Num
