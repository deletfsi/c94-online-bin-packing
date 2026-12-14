module
-- From a finite list of tolls to a valid chronological plan.
public import C94.Reduction

@[expose] public section


namespace C94.Temporal
open Classical Finset
noncomputable section

structure Grid (t : ℝ) (r : RowParams) where
  Q : Finset (ℝ × ℝ)
  ne : Q.Nonempty
  g : ℝ
  gn : 0 ≤ g
  gw : g ≤ r.w
  uv : r.u ≤ r.v
  w1 : r.w ≤ 1
  none : r.anc = none
  valid : ∀ b ∈ Q, t < b.1 ∧ 1/3 < b.1 ∧ b.1 ≤ 1/2 ∧ 0 ≤ b.2 ∧
      2*b.2 + g ≤ 1 ∧ b.2 + r.w + (r.v-r.u) ≤ 1

structure Pool where
  types : Finset ℕ
  V : ℕ → ℝ
  mass : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ mass i

def pool (τ : Table) (hτ : τ.WF) : ℕ → Pool
  | 0 => ⟨∅,fun _ => 0,fun _ => 0,fun _ => le_rfl⟩
  | 1 => ⟨τ.ttypes,τ.T,τ.talpha,hτ.talpha_nonneg⟩
  | j+2 => ⟨τ.stypes j,fun i => (i:ℝ)*τ.ub j,τ.salpha j,hτ.salpha_nonneg j⟩

variable {t : ℝ} {r : RowParams}
namespace Grid
def ax (P : Pool) (t : ℝ) := ∑ i ∈ P.types, if P.V i ≤ t then P.mass i else 0
def byq (P : Pool) (t q : ℝ) :=
  ∑ i ∈ P.types, if t < P.V i ∧ P.V i ≤ q then P.mass i else 0
def gain (G : Grid t r) (P : Pool) (b : ℝ × ℝ) := min (b.2*ax P t) (G.g*byq P t b.1)
def pick (G : Grid t r) (P : Pool) : ℝ × ℝ :=
  Classical.choose (Finset.exists_max_image G.Q (G.gain P) G.ne)
theorem pick_spec (G : Grid t r) (P : Pool) :
    G.pick P ∈ G.Q ∧ ∀ b ∈ G.Q, G.gain P b ≤ G.gain P (G.pick P) :=
  Classical.choose_spec (Finset.exists_max_image G.Q (G.gain P) G.ne)

lemma choice (G : Grid t r) (P : Pool) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ (G.pick P).2 ∧ d * ax P t ≤ G.g*byq P t (G.pick P).1 ∧
      d * ax P t = G.gain P (G.pick P) := by
  apply History.choose_discount
  · exact sum_nonneg (fun i _ => by split <;> first | exact P.nonneg i | exact le_rfl)
  · exact sum_nonneg (fun i _ => by split <;> first | exact P.nonneg i | exact le_rfl)
  · exact (G.valid _ (G.pick_spec P).1).2.2.2.1
  · exact G.gn
def cut (G : Grid t r) (P : Pool) := Classical.choose (G.choice P)
theorem cut_spec (G : Grid t r) (P : Pool) :
    0 ≤ G.cut P ∧ G.cut P ≤ (G.pick P).2 ∧
    G.cut P * ax P t ≤ G.g*byq P t (G.pick P).1 ∧
    G.cut P * ax P t = G.gain P (G.pick P) :=
  Classical.choose_spec (G.choice P)

def bump (V : ℝ) (b : ℝ × ℝ) : ℝ := if 1-b.1 < V then b.2 else 0
def bonus (G : Grid t r) (V : ℝ) := G.Q.sup' G.ne (bump V)
def positive (G : Grid t r) (V : ℝ) := if 1-t ≤ V then 1 else r.w + G.bonus V
theorem bonus_ge (G : Grid t r) (V : ℝ) : 0 ≤ G.bonus V := by
  obtain ⟨b,hb⟩ := G.ne
  apply le_trans _ (Finset.le_sup' (bump V) hb)
  unfold bump; split
  · exact (G.valid b hb).2.2.2.1
  · exact le_rfl
theorem le_one (G : Grid t r) (V : ℝ) : r.w + G.bonus V ≤ 1 := by
  rw [add_comm,← le_sub_iff_add_le]
  apply Finset.sup'_le
  intro b hb
  have hv := (G.valid b hb).2.2.2.2.2
  unfold bump; split <;> linarith [G.uv,G.w1]
theorem inc (G : Grid t r) {V U : ℝ} (hu : V ≤ U) : G.positive V ≤ G.positive U := by
  unfold positive
  split_ifs with a b c
  · exact le_rfl
  · linarith
  · exact G.le_one V
  apply add_le_add_right
  apply Finset.sup'_le
  intro b hb
  apply le_trans _ (Finset.le_sup' (bump U) hb)
  unfold bump
  split_ifs <;> linarith [(G.valid b hb).2.2.2.1]

def plan (G : Grid t r) (τ : Table) (hτ : τ.WF) : Plan t r where
  price := G.positive
  d i := if i = 0 then 0 else G.cut (pool τ hτ i)
  g i := if i = 0 then 0 else G.g
  q i := (G.pick (pool τ hτ i)).1
  d0 := by simp
  g0 := by simp
  qt i := (G.valid _ (G.pick_spec (pool τ hτ i)).1).1
  qh i := (G.valid _ (G.pick_spec (pool τ hτ i)).1).2.2.1
  q3 i := (G.valid _ (G.pick_spec (pool τ hτ i)).1).2.1
  dn i := by split; exact le_rfl; exact (G.cut_spec _).1
  gn i := by split; exact le_rfl; exact G.gn
  gw i := by split; exact le_trans G.gn G.gw; exact G.gw
  allowance i := by
    have he := (G.valid _ (G.pick_spec (pool τ hτ i)).1).2.2.2.2.1
    have hc := (G.cut_spec (pool τ hτ i)).2.1
    split_ifs <;> linarith
  room i := by
    have he := (G.valid _ (G.pick_spec (pool τ hτ i)).1).2.2.2.2.2
    have hc := G.cut_spec (pool τ hτ i)
    split <;> linarith [hc.1,hc.2.1]
  pmin V _ := by unfold positive; split; exact G.w1; linarith [G.bonus_ge V]
  pmax V _ := by unfold positive; split; exact le_rfl; exact G.le_one V
  lone V _ hh := ite_eq_left (by linarith : 1-t ≤ V)
  mono _ _ _ hh := G.inc hh
  toll i V _ hv := by
    let P := pool τ hτ i
    have hb := (G.pick_spec P).1
    have hm : (G.pick P).2 ≤ G.bonus V := by
      have := Finset.le_sup' (bump V) hb
      unfold bump at this
      rw [ite_eq_left hv] at this
      exact this
    have hc := G.cut_spec P
    change r.w + (if i = 0 then 0 else G.cut P) ≤ G.positive V
    unfold positive; split_ifs <;> linarith [hc.1,hc.2.1,G.le_one V]
  uv := G.uv
  w0 := le_trans G.gn G.gw
  w1 := G.w1
  noAnc := G.none

lemma budget (G : Grid t r) (P : Pool) :
    ∑ i ∈ P.types, P.mass i * (if P.V i ≤ t then G.cut P
                    else if P.V i ≤ (G.pick P).1 then -G.g else 0) ≤ 0 := by
  have h := (G.cut_spec P).2.2.1
  apply le_trans _ (sub_nonpos.mpr h)
  unfold ax byq
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : P.V i ≤ t
  · simp [hi,not_lt.mpr hi,mul_comm]
  · simp only [hi,ite_false,not_le.mp hi,true_and]
    split <;> ring

theorem balanced (G : Grid t r) (τ : Table) (hτ : τ.WF) : Balanced τ (G.plan τ hτ) := by
  constructor
  · intro j _; exact G.budget (pool τ hτ (j+2))
  · intro k _; exact G.budget (pool τ hτ 1)



/-- The ten fixed thresholds and their exact surcharges. -/
def markers : Finset (ℝ × ℝ) := {
  (49/100,441/50000),
  (29/60,819/50000),
  (4773/10000,1197/50000),
  (47/100,1512/50000),
  (7/15,1701/50000),
  (11/24,2500/50000),
  (9/20,3100/50000),
  (69/160,4400/50000),
  (41/100,5750/50000),
  (753/2000,7950/50000)}

theorem markers_bounds : ∀ b ∈ markers, (349:ℝ)/1000 < b.1 ∧
    1/3 < b.1 ∧ b.1 ≤ 1/2 ∧ 0 ≤ b.2 ∧
    2*b.2 + 11/20 ≤ 1 ∧ b.2 ≤ 7950/50000 := by
  intro b hb
  simp only [markers,Finset.mem_insert,Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def ten {τ : Table} (hv : RowValid τ t r)
    (hy : r.y ≤ 349/1000) (hw : 3/5 ≤ r.w)
    (hb : r.w + 7950/50000 + r.v-r.u ≤ 1) (hn : r.anc = Option.none) : Grid t r where
  Q := markers
  ne := ⟨(49/100,441/50000),Finset.mem_insert_self _ _⟩
  g := 11/20
  gn := by norm_num
  gw := by linarith
  uv := hv.uv
  w1 := hv.w1
  none := hn
  valid b h := by
    obtain ⟨ht,h3,hh,he,hg,hm⟩ := markers_bounds b h
    exact ⟨by linarith [hv.ty],h3,hh,he,hg,by linarith⟩

end Grid
end
end C94.Temporal
