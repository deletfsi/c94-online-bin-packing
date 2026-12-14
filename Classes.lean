module
-- Exact links to two classes. The bounds hold throughout the two real intervals.
public import Bank
public import Guards

@[expose] public section

namespace WU6
open C94 Classical C94.Cert C94.Temporal C94.Temporal.Num
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
attribute [local irreducible] propL bL resL records

theorem constants :
    tbl.b 342 = 1/3 ∧ tbl.ub 342 = 6401/19200 ∧
    tbl.d 342 = 4264499527058857 / 5735500472941144 ∧
    tbl.b 582 = 1/7 ∧ tbl.ub 582 = 23/160 := by
  have h : edge 342 = (1,2) ∧ edge 341 = (6401,19199) ∧
      portion 342 = (4264499527058857,5735500472941143) ∧
      edge 582 = (1,6) ∧ edge 581 = (23,159) := by decide +kernel
  unfold Table.ub
  norm_num [← edge_val 342,← edge_val 341,← edge_val 582,← edge_val 581,
    ← portion_val 342 (by decide) (by decide),h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,val]

lemma smallRow (f : ℕ → ℝ) :
    (∑ i ∈ tbl.stypes 582, tbl.salpha 582 i * f i) /
    (∑ i ∈ tbl.stypes 582, (i:ℝ) * tbl.salpha 582 i) =
    (244346601051479*f 2+249260722407550*f 3+627254105112399*f 6) /
    (2*244346601051479+3*249260722407550+6*627254105112399) := by
  have h : classRow 582 = (1120861428571428,
      [(2,244346601051479,1120861428571428,244346601051479),
       (3,124630361203775,560430714285714,249260722407550),
       (6,209084701704133,373620476190476,627254105112399)]) := by decide +kernel
  have h1 : tbl.stypes 582 = {2,3,6} := by
    change ((classRow 582).2.map (·.1)).toFinset = _
    rw [h];rfl
  have h2 (i : ℕ) : tbl.salpha 582 i = lookup (classRow 582).2 i := rfl
  rw [h1]
  norm_num [Finset.sum_insert, h2,h,lookup,q]
  ring

def bigFloor (t w : ℝ) := if t < 1/3 then 147/1000+4264/10000*w else 4264/10000
def smallFloor (t w : ℝ) :=
  (if t < 23/80 then 986/10000 else 0) + 1254/10000*(if t < 11/80 then w else 1)
def floorFn (t w : ℝ) (b : Bool) :=
  if b then bigFloor t w else smallFloor t w

variable {t : ℝ} {r : RowParams} {x : Item}
lemma bigClass (hx : accepts true x) : tbl.b 342 < x.size ∧ x.size ≤ tbl.ub 342 := by
  norm_num [accepts,units,size] at hx
  rw [constants.1,constants.2.1];constructor <;> linarith [hx.1,hx.2]
lemma smallClass (hx : accepts false x) : tbl.b 582 < x.size ∧ x.size ≤ tbl.ub 582 := by
  norm_num [accepts,units,size] at hx
  rw [constants.2.2.2.1,constants.2.2.2.2];constructor <;> linarith [hx.1,hx.2]

lemma bigBound (hx : accepts true x) (hv : RowValid tbl t r)
    (a : Menu.Choice t r) (hg : Guard t r a) :
    bigFloor t r.w ≤ Menu.W a x := by
  have hx' := bigClass hx
  have th (h : tbl.IsThr t 342) : bigFloor t r.w ≤ if x.size ≤ t then r.u else r.v := by
    have hi := (hv.dual 342 h).1
    rw [constants.2.2.1] at hi
    have hh := h.2.2.1
    rw [constants.1] at hh
    rw [bigFloor,ite_eq_right (by linarith)]
    split <;> linarith only [hi,hv.w1,hv.uv]
  have reg (f g : ℝ) (f0 : 0 ≤ f) (g0 : r.w ≤ g)
      (hl : t < 1/3 → f = 1) (hh : 1/3 ≤ t → g = 1) :
      bigFloor t r.w ≤ ((1-tbl.d 342)*f + tbl.d 342*g)/(1+tbl.d 342) := by
    rw [constants.2.2.1,bigFloor,le_div_iff₀ (by norm_num)]
    split
    · rename_i ht
      linarith only [hl ht,g0,hv.w0]
    · rename_i ht
      linarith only [hh (le_of_not_gt ht),f0]
  have hu := constants.2.1
  have hn : ¬1/2 < tbl.ub 342 := by rw [hu];norm_num
  have hp : 1/2 < 2*tbl.ub 342 := by rw [hu];norm_num
  have hbig (ht : 1/3 ≤ t) : 1-2*tbl.ub 342 < t := by rw [hu];linarith
  have hs (ht : t < 1/3) : ¬tbl.ub 342 ≤ t := by rw [hu];linarith
  cases a with
  | none =>
    change _ ≤ C94.wt tbl t r x
    rw [tbl_WF.wt_large t r (j:=342) (by decide) le_rfl hx'.1 hx'.2]
    split
    · exact th (by assumption)
    rw [ite_eq_right hg.clean]
    apply reg
    · unfold Table.r1 chargeOf;rw [ite_eq_right hn];split <;> linarith [hv.w1]
    · unfold Table.r2 chargeOf;rw [ite_eq_left hp];split <;> linarith [hv.w1]
    · intro ht;unfold Table.r1 chargeOf;rw [ite_eq_right hn,ite_eq_right (hs ht)]
    · intro ht;unfold Table.r2 chargeOf;rw [ite_eq_left hp,ite_eq_left (by linarith [hbig ht])]
  | some G =>
    let D := G.plan tbl tbl_WF
    change _ ≤ C94.Temporal.wt tbl D x
    rw [C94.Temporal.wt_large tbl_WF D (j:=342) (by decide) le_rfl hx'.1 hx'.2]
    split
    · exact th (by assumption)
    rw [ite_eq_right hg.clean]
    apply reg
    · exact bill_nn D
    · unfold r2 bill;rw [ite_eq_left hp];exact D.pmin _ hp
    · intro ht;unfold r1;rw [plain_neg D hn,ite_eq_right (hs ht)]
    · intro ht;unfold r2 bill;rw [ite_eq_left hp];exact D.lone _ hp (hbig ht)
end
end WU6
