module
-- Direct rational evaluation of all proxy prices, independently of the sweep.
public import C94.Link

@[expose] public section

namespace C94.Temporal.Eval
open C94.Cert Num
set_option maxHeartbeats 1200000
attribute [local irreducible] propL bL resL records C94.Cert.cL

def rat (a : F) : ℚ := a.1 / ((a.2:ℚ) + 1)
def raw (a : ℕ × ℕ) : ℚ := (a.1 : ℚ) / a.2
def middle (p : Record) : ℚ := (rat p.x + rat p.y) / 2
def bd (j : ℕ) : ℚ := raw (bL.getD j (0,1))
def ub (j : ℕ) : ℚ := bd (j-1)
def reserve (i : ℕ) : ℚ := raw (resL.getD (i-1) (0,1))
def band (k : ℕ) : ℚ := raw (C94.Cert.cL.getD k (0,1))
@[simp] lemma rat_eq (a : F) : (rat a : ℝ) = val a := by simp [rat,val]
@[simp] lemma raw_eq (a : ℕ × ℕ) : (raw a : ℝ) = q a := by simp [raw,q]
@[simp] lemma middle_eq (p : Record) : (middle p : ℝ) = mid p.row := by
  simp [middle,mid,Record.row]
@[simp] lemma bd_eq (j : ℕ) : (bd j : ℝ) = tbl.b j := raw_eq _
@[simp] lemma ub_eq (j : ℕ) : (ub j : ℝ) = tbl.ub j := bd_eq _
@[simp] lemma reserve_eq (i : ℕ) : (reserve i : ℝ) = tbl.T i := raw_eq _
@[simp] lemma band_eq (k : ℕ) : (band k : ℝ) = tbl.c k := raw_eq _

abbrev Shares := List (ℕ × ℕ × ℕ × ℕ)
def weighted (l : Shares) (f : ℕ → ℚ) : ℚ :=
  (l.map fun e => raw (e.2.1,e.2.2.1) * f e.1).sum
lemma weighted_eq (l : Shares) (f : ℕ → ℚ) (h : (l.map Prod.fst).Nodup) :
    (weighted l f : ℝ) =
      ∑ i ∈ (l.map Prod.fst).toFinset, lookup l i * (f i:ℝ) := by
  induction l with
  | nil => simp [weighted]
  | cons e l ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    have hl : lookup (e :: l) e.1 = q (e.2.1,e.2.2.1) := by simp [lookup]
    rw [List.map_cons,List.toFinset_cons,Finset.sum_insert (by simpa using h.1),hl]
    have he : weighted (e::l) f = raw (e.2.1,e.2.2.1)*f e.1 + weighted l f := by
      simp [weighted]
    rw [he,Rat.cast_add,Rat.cast_mul,raw_eq,ih h.2]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hn : e.1 ≠ i := fun h' => h.1 (h' ▸ List.mem_toFinset.mp hi)
    simp [lookup,hn]

def items (j : ℕ) : Shares := (classRow j).2
lemma items_ok {j : ℕ} (hl : 342 < j) (hh : j ≤ 984) : ((items j).map Prod.fst).Nodup :=
   (rowOK_spec (row_facts hl hh)).1

def perBand (k i : ℕ) : ℚ :=
  max (reserve i - band (k-1)) (band k * (⌊reserve i / band (k-1)⌋₊:ℚ))
def tinyB : ℚ := 1750699999999999880109 / 2747208944194742647900
def checkBands : Bool := (List.range' 1 15).all (fun k =>
   decide (tinyB ≤ weighted (items 984) (perBand k)))

lemma floor_cast (a : ℚ) : ⌊a⌋₊ ≤ ⌊(a:ℝ)⌋₊ := by
  by_cases h : 0 ≤ a
  · exact Nat.le_floor (by exact_mod_cast Nat.floor_le h)
  · rw [Nat.floor_of_nonpos (not_le.mp h).le]; exact Nat.zero_le _

lemma band_le (k i : ℕ) : (perBand k i:ℝ) ≤ tbl.Fband k i := by
  simp only [perBand,Rat.cast_max,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,reserve_eq,band_eq,
    Table.Fband,Table.bandLo,Table.bandHi,Table.tinyK]
  apply max_le_max le_rfl
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ tbl.c k from q_nonneg _)
  apply Nat.cast_le.mpr
  have hh := floor_cast (reserve i / band (k-1))
  rw [Rat.cast_div,reserve_eq,band_eq] at hh
  exact hh

lemma min_fill (hc : checkBands = true) : (tinyB:ℝ) ≤ tbl.tinyB := by
  have hn : (Finset.Icc 1 tbl.nb).Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by decide⟩⟩
  unfold Table.tinyB
  rw [dite_eq_left hn]
  apply Finset.le_inf'
  intro k hk
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hk
  have hx : k ≤ 15 := hh
  have ht := List.all_eq_true.mp hc k (List.mem_range'_1.mpr ⟨hl,by omega⟩)
  have he : tinyB ≤ weighted (items 984) (perBand k) := of_decide_eq_true ht
  have hr : (tinyB:ℝ) ≤ (weighted (items 984) (perBand k):ℝ) := Rat.cast_le.mpr he
  rw [weighted_eq _ _ (items_ok (by decide) (by decide))] at hr
  apply le_trans hr
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (band_le k i)
    (tbl_WF.talpha_nonneg i)
end C94.Temporal.Eval
