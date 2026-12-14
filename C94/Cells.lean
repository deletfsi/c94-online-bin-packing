module
-- A whole open interval of thresholds is covered by one pair of menus.
public import C94.Menus

@[expose] public section

namespace C94.Temporal
open Classical Finset C94.Cert
noncomputable section
set_option maxHeartbeats 1200000

def Inside (r : RowParams) (t : ℝ) : Prop := r.x < t ∧ t < r.y
def Outside (r : RowParams) (v : ℝ) : Prop := v ≤ r.x ∨ r.y ≤ v
def Cut (r : RowParams) (V : ℝ) : Prop := Outside r (min V (1-V))
structure Breaks (r : RowParams) : Prop where
  b : ∀ j, 1 ≤ j → j ≤ tbl.M → Outside r (tbl.b j)
  pair : ∀ j, 2 ≤ j → j ≤ tbl.L → Cut r (2*tbl.ub j)
  small : ∀ j, tbl.L < j → j ≤ tbl.M → ∀ i ∈ tbl.stypes j, Cut r (i*tbl.ub j)
  tiny : ∀ i ∈ tbl.ttypes, Cut r (tbl.T i)

variable {r : RowParams} {t s V : ℝ}
lemma lt_eq (a : Inside r t) (b : Inside r s) (h : Outside r V) :
    (V < t ↔ V < s) ∧ (t ≤ V ↔ s ≤ V) ∧ (V ≤ t ↔ V ≤ s) := by
  unfold Inside at a b; rcases h with h|h <;> refine ⟨?_,?_,?_⟩
  all_goals constructor <;> intro <;> linarith

lemma cut_eq (a : Inside r t) (b : Inside r s) (ht : t < 1/2) (hs : s < 1/2)
    (h : Cut r V) : (V ≤ t ↔ V ≤ s) ∧ (1-t ≤ V ↔ 1-s ≤ V) := by
  unfold Cut at h
  by_cases hn : V ≤ 1/2
  · rw [min_eq_left (by linarith)] at h
    exact ⟨(lt_eq a b h).2.2,by constructor <;> intro <;> linarith⟩
  · rw [min_eq_right (by linarith)] at h
    have he := (lt_eq a b h).2.2
    refine ⟨by constructor <;> intro <;> linarith,?_⟩
    constructor
    · intro h; have := he.mp (by linarith); linarith
    · intro h; have := he.mpr (by linarith); linarith

structure Cell (r : RowParams) (t s : ℝ) : Prop where
  a : Inside r t
  b : Inside r s
  ht : t < 1/2
  hs : s < 1/2
  cuts : Breaks r

namespace Cell
variable (c : Cell r t s)
include c

theorem thr (j : ℕ) : tbl.IsThr t j ↔ tbl.IsThr s j := by
  unfold Table.IsThr
  by_cases hj : 2 ≤ j ∧ j ≤ tbl.L
  · have hm := tbl_WF.L_le
    have h1 := lt_eq c.a c.b (c.cuts.b j (by omega) (by omega))
    have h2 := lt_eq c.a c.b (c.cuts.b (j-1) (by omega) (by omega))
    rw [h1.1,Table.ub,h2.2.1]
  · tauto

theorem valid (hv : RowValid tbl t r) : RowValid tbl s r where
  xt := c.b.1
  ty := c.b.2
  u0 := hv.u0
  uv := hv.uv
  v1 := hv.v1
  w0 := hv.w0
  w1 := hv.w1
  f1 := hv.f1
  dual j hj := hv.dual j ((c.thr j).mpr hj)
  anc := hv.anc

lemma static {V : ℝ} (h : Cut r V) : chargeOf t r.w V = chargeOf s r.w V := by
  obtain ⟨h1,h2⟩ := cut_eq c.a c.b c.ht c.hs h
  unfold chargeOf; simp only [propext h1,propext h2]

lemma X (P : Pool) (h : ∀ i ∈ P.types, Cut r (P.V i)) :
    Grid.ax P t = Grid.ax P s := by
  apply sum_congr rfl
  intro i hi; simp only [propext (cut_eq c.a c.b c.ht c.hs (h i hi)).1]

lemma Y (P : Pool) (h : ∀ i ∈ P.types, Cut r (P.V i)) (q : ℝ) :
    Grid.byq P t q = Grid.byq P s q := by
  apply sum_congr rfl
  intro i hi
  have he := (cut_eq c.a c.b c.ht c.hs (h i hi)).1
  have hf : t < P.V i ↔ s < P.V i := by rw [←not_le,←not_le,he]
  simp only [propext hf]

variable (G : Grid t r) (H : Grid s r) (eqQ : G.Q = H.Q) (eqg : G.g = H.g)
include eqQ eqg
omit eqQ in
lemma gain (P : Pool) (h : ∀ i ∈ P.types, Cut r (P.V i)) :
    G.gain P = H.gain P := by
  funext b
  unfold Grid.gain
  rw [c.X P h,c.Y P h,eqg]

lemma pick (P : Pool) (h : ∀ i ∈ P.types, Cut r (P.V i)) : G.pick P = H.pick P := by
  have he := c.gain G H eqg P h
  unfold Grid.pick
  congr 1
  simp only [eqQ,he]

lemma discount (P : Pool) (h : ∀ i ∈ P.types, Cut r (P.V i)) : G.cut P = H.cut P := by
  have he := c.gain G H eqg P h
  have hp := c.pick G H eqQ eqg P h
  unfold Grid.cut
  congr 1
  simp only [eqg,he,hp,c.X P h,c.Y P h]

lemma charge (j : ℕ) (h : ∀ i ∈ (pool tbl tbl_WF j).types, Cut r ((pool tbl tbl_WF j).V i))
    {V : ℝ} (hv : Cut r V) :
    bill (G.plan tbl tbl_WF) j V = bill (H.plan tbl tbl_WF) j V := by
  have he := c.discount G H eqQ eqg _ h
  have hu : G.bonus V = H.bonus V := by unfold Grid.bonus; congr 1
  obtain ⟨h1,h2⟩ := cut_eq c.a c.b c.ht c.hs hv
  simp only [bill,Grid.plan,Grid.positive,propext h1,propext h2,hu,he]

omit eqQ eqg
open Menu
inductive Related : Choice t r → Choice s r → Prop where
  | basic : Related none none
  | active (G : Grid t r) (H : Grid s r) : G.Q = H.Q → G.g = H.g → Related (some G) (some H)

variable {a : Choice t r} {b : Choice s r} (hab : Related a b)
include hab

lemma densities : density a = density b := by
  cases hab with
  | basic =>
    simp only [density,Table.tinyD]
    congr 2
    apply sum_congr rfl
    intro i hi
    unfold Table.rT
    rw [c.static (c.cuts.tiny i hi)]
  | active G H hQ hg =>
    simp only [density,tinyD]
    congr 2
    apply sum_congr rfl
    intro i hi
    unfold rT
    rw [c.charge G H hQ hg 1 (fun k hk => c.cuts.tiny k hk) (c.cuts.tiny i hi)]

lemma lows (j : ℕ) (hj : j ∈ Icc 2 tbl.M) : low a j = low b j := by
  obtain ⟨h2,hm⟩ := mem_Icc.mp hj
  unfold low
  simp only [c.thr j]
  by_cases hL : j ≤ tbl.L
  · have hub : Cut r (tbl.ub j) := by
      have h := tbl_WF.ub_le_half h2 hm
      unfold Cut
      rw [min_eq_left (by linarith)]
      exact c.cuts.b (j-1) (by omega) (by omega)
    have hp := c.cuts.pair j h2 hL
    cases hab with
    | basic =>
      simp only [ite_eq_left hL,Table.zL,Table.r1,Table.r2,c.static hub,c.static hp]
    | active G H hQ hg =>
      have hc : ∀ i ∈ (pool tbl tbl_WF 0).types, Cut r ((pool tbl tbl_WF 0).V i) := by
        intro i hi; simp [pool] at hi
      simp only [ite_eq_left hL,zL,r1,r2,c.charge G H hQ hg 0 hc hub,c.charge G H hQ hg 0 hc hp]
  · have hc := c.cuts.small j (lt_of_not_ge hL) hm
    cases hab with
    | basic =>
      simp only [ite_eq_right hL,Table.zS]
      congr 1
      apply sum_congr rfl
      intro i hi
      unfold Table.rS
      rw [c.static (hc i hi)]
    | active G H hQ hg =>
      simp only [ite_eq_right hL,zS]
      congr 1
      apply sum_congr rfl
      intro i hi
      unfold rS
      rw [c.charge G H hQ hg (j+2) hc (hc i hi)]

lemma gaps : gap a = gap b := by
  unfold gap
  have hf : (Icc 2 tbl.M).filter (fun j => tbl.b j < t) =
      (Icc 2 tbl.M).filter (fun j => tbl.b j < s) := by
    apply Finset.filter_congr
    intro j hj
    obtain ⟨h₂,hm⟩ := mem_Icc.mp hj
    exact (lt_eq c.a c.b (c.cuts.b j (by omega) hm)).1
  rw [hf]
  apply image_congr
  intro j hj; simp only [c.lows hab j (mem_filter.mp hj).1]

lemma wholes : whole a = whole b := by
  have hl : lowMenu a = lowMenu b := by
    apply image_congr
    intro j hj; simp only [c.lows hab j hj]
  have ht : (∃ j, tbl.IsThr t j) ↔ ∃ j, tbl.IsThr s j :=
    exists_congr (fun j => c.thr j)
  have hh : huge a = huge b := by
    cases hab with
    | basic => rfl
    | active G H hQ hg => simp only [huge,hQ]
  simp only [whole,hl,highs,propext ht,hh]

omit hab

def OpenGrid (a : Choice t r) : Prop := ∀ G, a = some G → ∀ b ∈ G.Q, r.y ≤ b.1
lemma transfer (a : Choice t r) (ha : OpenGrid a) : ∃ b : Choice s r, Related a b := by
  cases a with
  | none => exact ⟨none,.basic⟩
  | some G =>
    let H : Grid s r := {
      Q := G.Q, ne := G.ne, g := G.g, gn := G.gn, gw := G.gw, uv := G.uv,
      w1 := G.w1, none := G.none,
      valid := fun p hp => ⟨lt_of_lt_of_le c.b.2 (ha G rfl p hp),(G.valid p hp).2⟩ }
    exact ⟨some H,.active G H rfl rfl⟩

end Cell

/-- Checking one midpoint suffices. All checks in this definition concern
fixed class keys and the two menus at that midpoint. -/
def mid (r : RowParams) : ℝ := (r.x+r.y)/2
structure RowProof (r : RowParams) (R : ℝ) : Prop where
  lt : r.x < r.y
  high : r.y ≤ 1/2
  cuts : Breaks r
  valid : RowValid tbl (mid r) r
  tests : ∃ a : Menu.Choice (mid r) r, Cell.OpenGrid a ∧
    Knap (Menu.whole a) 1 (Menu.density a) 0 R ∧
    Knap (Menu.gap a) r.y (Menu.density a) 1 R

theorem row_extension {R : ℝ} (h : RowProof r R) (hi : Inside r s) :
    RowValid tbl s r ∧ ∃ b : Menu.Choice s r,
      Knap (Menu.whole b) 1 (Menu.density b) 0 R ∧
      Knap (Menu.gap b) r.y (Menu.density b) 1 R := by
  have c : Cell r (mid r) s := {
    a := ⟨h.valid.xt,h.valid.ty⟩, b := hi, ht := lt_of_lt_of_le h.valid.ty h.high,
    hs := lt_of_lt_of_le hi.2 h.high, cuts := h.cuts }
  obtain ⟨a,ho,h1,h2⟩ := h.tests
  obtain ⟨b,hb⟩ := c.transfer a ho
  refine ⟨c.valid h.valid,b,?_⟩
  rw [← c.gaps hb,← c.wholes hb,← c.densities hb]
  exact ⟨h1,h2⟩

def Chain : ℝ → List RowParams → Prop
  | x, [] => x = 1/2
  | x, r::rs => r.x = x ∧ Chain r.y rs

lemma cover {x : ℝ} {rs : List RowParams} (hc : Chain x rs)
    (he : t ∉ (rs.map (·.y)).toFinset) (hl : x < t) (hh : t < 1/2) :
    ∃ r ∈ rs, Inside r t := by
  induction rs generalizing x with
  | nil => change x = 1/2 at hc; linarith
  | cons r rs ih =>
    obtain ⟨hx,hr⟩ := hc
    simp only [List.map_cons,List.toFinset_cons,mem_insert,not_or] at he
    rcases lt_or_gt_of_ne he.1 with h|h
    · exact ⟨r,List.mem_cons_self,by rw [← hx] at hl; exact ⟨hl,h⟩⟩
    · obtain ⟨a,ha,hg⟩ := ih hr he.2 h
      exact ⟨a,List.mem_cons_of_mem _ ha,hg⟩

/-- Conditional theorem. The checked file contains the full reduction, but
not a proof of the 3000 numerical RowProof obligations. -/
theorem finite_reduction (rs : List RowParams) (R : ℝ)
    (chain : Chain 0 rs) (rows : ∀ r ∈ rs, RowProof r R) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound R 12351 ∧
      Constant94a.C94 ≤ (R : EReal) := by
  have hc : RowChecks (rs.map (·.y)).toFinset R := by
    intro t he ht0 ht1
    obtain ⟨r,hr,hi⟩ := cover chain he ht0 ht1
    exact ⟨r,row_extension (rows r hr) hi⟩
  obtain ⟨hp,ha,hu⟩ := check_reduction _ _ hc
  exact ⟨hp,ha,le_trans (iInf₂_le c94 c94_feasible) hu⟩

end
end C94.Temporal
