module
-- Convert the continuous discount maximization into a rational expression.
public import C94.EvalRates

@[expose] public section

namespace C94.Temporal.Eval
open C94.Cert Num
set_option maxHeartbeats 1100000
attribute [local irreducible] propL bL resL records

def X (l : Shares) (v : ℕ → ℚ) (t : ℚ) : ℚ :=
  weighted l (fun i => if v i ≤ t then 1 else 0)
def Y (l : Shares) (v : ℕ → ℚ) (t b : ℚ) : ℚ :=
  weighted l (fun i => if t < v i ∧ v i ≤ b then 1 else 0)
def reward (l : Shares) (v : ℕ → ℚ) (t : ℚ) (a : Mark) : ℚ :=
  min (a.2 * X l v t) (11/20 * Y l v t a.1)
def total (l : Shares) (v : ℕ → ℚ) (p : Record) : ℚ :=
  weighted l (fun i => fee p (v i)) -
   if p.active then peak (reward l v (middle p)) rates else 0

structure Links (l : Shares) (v : ℕ → ℚ) (P : Pool) : Prop where
  nd : (l.map Prod.fst).Nodup
  types : (l.map Prod.fst).toFinset = P.types
  mass : lookup l = P.mass
  vol : ∀ i, (v i:ℝ) = P.V i

section
variable {l : Shares} {v : ℕ → ℚ} {P : Pool}
lemma weighted_pool (h : Links l v P) (f : ℕ → ℚ) :
    (weighted l f : ℝ) = ∑ i ∈ P.types, P.mass i * (f i:ℝ) := by
  rw [weighted_eq _ _ h.nd,h.types,h.mass]
lemma X_eq (h : Links l v P) (t : ℚ) : (X l v t:ℝ) = Grid.ax P t := by
  rw [X,weighted_pool h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← h.vol i,Rat.cast_le]
  split <;>simp
lemma Y_eq (h : Links l v P) (t b : ℚ) : (Y l v t b:ℝ) = Grid.byq P t b := by
  rw [Y,weighted_pool h]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← h.vol i,Rat.cast_le,Rat.cast_lt]
  split <;>simp

variable {p : Record} (G : Grid (mid p.row) p.row)
lemma reward_eq (h : Links l v P) (hg : G.g = 11/20) (a : Mark) :
    (reward l v (middle p) a:ℝ) = G.gain P (embed a) := by
  simp only [reward,Rat.cast_min,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,X_eq h,Y_eq h,
    Grid.gain,hg,embed,middle_eq]

lemma best_eq (h : Links l v P) (hg : G.g = 11/20) (hq : G.Q = Grid.markers) :
    (peak (reward l v (middle p)) rates:ℝ) = G.cut P * Grid.ax P (mid p.row) := by
  apply le_antisymm
  · have hn : 0 ≤ G.cut P * Grid.ax P (mid p.row) :=
      mul_nonneg (G.cut_spec P).1 (Finset.sum_nonneg (fun i _ => by
        split <;> first | exact P.nonneg i | exact le_rfl))
    apply peak_le _ _ hn
    intro a ha
    rw [reward_eq G h hg,(G.cut_spec P).2.2.2]
    exact (G.pick_spec P).2 _ (by rw [hq]; exact grid_in a ha)
  · obtain ⟨a,ha,he⟩ := grid_out _ (hq ▸ (G.pick_spec P).1)
    rw [(G.cut_spec P).2.2.2,← he,← reward_eq G h hg]
    exact le_peak _ ha

lemma total_none (h : Links l v P) (ho : p.active = false) :
    (total l v p:ℝ) = ∑ i ∈ P.types, P.mass i * chargeOf (mid p.row) p.row.w (P.V i) := by
  simp only [total,ho,Bool.false_eq_true,ite_false,sub_zero,weighted_pool h,fee_none p ho,h.vol]

lemma total_some (h : Links l v P) (ho : p.active = true) (hg : G.g = 11/20)
    (hq : G.Q = Grid.markers) (a : ℕ) (hn : a ≠ 0) (he : pool tbl tbl_WF a = P) :
    (total l v p:ℝ) = ∑ i ∈ P.types, P.mass i * bill (G.plan tbl tbl_WF) a (P.V i) := by
  simp only [total,ho,ite_true,Rat.cast_sub,weighted_pool h,best_eq G h hg hq]
  rw [Grid.ax,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hd : (G.plan tbl tbl_WF).d a = G.cut P := by simp [Grid.plan,hn,he]
  rw [← h.vol i,← fee_some p ho G hq _ a,hd]
  split <;> ring
end

def sizeAt (j i : ℕ) : ℚ := i * ub j
lemma small_link (j : ℕ) (h : 342 < j) (h' : j ≤ 983) :
    Links (items j) (sizeAt j) (pool tbl tbl_WF (j+2)) where
  nd := items_ok h (by omega)
  types := rfl
  mass := rfl
  vol i := by simp only [sizeAt,Rat.cast_mul,Rat.cast_natCast,ub_eq];rfl

lemma tiny_link : Links (items 984) reserve (pool tbl tbl_WF 1) where
  nd := items_ok (by decide) (by decide)
  types := rfl
  mass := rfl
  vol i := reserve_eq i

def smallPrice (j : ℕ) (p : Record) : ℚ :=
   total (items j) (sizeAt j) p / weighted (items j) Nat.cast
lemma small_eq (j : ℕ) (hl : 342 < j) (hh : j ≤ 983) (p : Record) (hv : Valid p) :
    (smallPrice j p:ℝ) = Menu.low (which p hv) j := by
  have he : (weighted (items j) Nat.cast:ℝ) =
      ∑ i ∈ tbl.stypes j, (i:ℝ) * tbl.salpha j i := by
    rw [weighted_eq _ _ (items_ok hl (by omega))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Rat.cast_natCast,mul_comm]; rfl
  rw [smallPrice,Rat.cast_div,he,Menu.low.eq_def,ite_eq_right (not_le.mpr hl : ¬j ≤ tbl.L)]
  unfold which
  by_cases ho : p.active = true
  · rw [dite_eq_left ho]
    let G := Grid.ten hv.valid (hv.extra ho).1 (hv.extra ho).2.1 (hv.extra ho).2.2.1 (hv.extra ho).2.2.2
    rw [total_some G (small_link j hl hh) ho rfl rfl (j+2) (by omega) rfl]
    rfl
  · rw [dite_eq_right ho]
    rw [total_none (small_link j hl hh) (Bool.eq_false_iff.mpr ho)]
    rfl
end C94.Temporal.Eval
