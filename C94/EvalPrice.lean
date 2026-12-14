module
-- Exact price calculation for ordinary, threshold and anchored classes.
public import C94.EvalPool
public import C94.Fill

@[expose] public section

namespace C94.Temporal.Eval
open C94.Cert Num
set_option maxHeartbeats 1400000
attribute [local irreducible] propL bL resL records

def rho (p : Record) : ℚ := rat p.f * (total (items 984) reserve p / tinyB)
lemma rho_ge (p : Record) (hv : Valid p) : Menu.density (which p hv) ≤ (rho p:ℝ) := by
  have hf : (0:ℝ) ≤ p.row.f := le_trans zero_le_one hv.valid.f1
  have hb : (0:ℝ) < (tinyB:ℝ) := by norm_num [tinyB]
  rw [rho,Rat.cast_mul,Rat.cast_div,rat_eq]
  unfold which
  by_cases ho : p.active = true
  · let G := Grid.ten hv.valid (hv.extra ho).1 (hv.extra ho).2.1 (hv.extra ho).2.2.1 (hv.extra ho).2.2.2
    rw [dite_eq_left ho,total_some G tiny_link ho rfl rfl 1 (by decide) rfl]
    change p.row.f * tinyD tbl (G.plan tbl tbl_WF) ≤ p.row.f *
       ((∑ i ∈ tbl.ttypes, tbl.talpha i * rT tbl (G.plan tbl tbl_WF) i) / (tinyB:ℝ))
    apply mul_le_mul_of_nonneg_left _ hf
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      mul_nonneg (tbl_WF.talpha_nonneg i) (bill_nn _)) hb tinyB_cert
  · rw [dite_eq_right ho,total_none tiny_link (Bool.eq_false_iff.mpr ho)]
    change p.row.f * tbl.tinyD (mid p.row) p.row.w ≤ p.row.f *
       ((∑ i ∈ tbl.ttypes, tbl.talpha i * tbl.rT (mid p.row) p.row.w i) / (tinyB:ℝ))
    apply mul_le_mul_of_nonneg_left _ hf
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun i _ =>
      mul_nonneg (tbl_WF.talpha_nonneg i) (chargeOf_nonneg hv.valid.w0 hv.valid.w1)) hb tinyB_cert

def threshold (p : Record) (j : ℕ) : Bool :=
  decide (bd j < middle p ∧ middle p ≤ ub j)
def splitAt (p : Record) (j : ℕ) : ℚ := 1-rat p.y-ub j
def beta (p : Record) (j : ℕ) : ℚ := (1-rat p.w) * (splitAt p j - bd j)
def anchorBase (p : Record) (j : ℕ) : ℚ :=
  (1-rat (portion j)*beta p j) / (1+rat (portion j))
def largePrice (j : ℕ) (p : Record) : ℚ :=
  if threshold p j then rat p.u else
    if p.a = j then anchorBase p j else
      let d := rat (portion j)
      ((1-d) * fee p (ub j) + d * fee p (2*ub j)) / (1+d)

variable {j : ℕ} (p : Record) (h2 : 2 ≤ j) (hl : j ≤ 342)
include h2 hl in
lemma thresh_eq : threshold p j = true ↔ tbl.IsThr (mid p.row) j := by
  have hh : j ≤ tbl.L := hl
  simp only [threshold,decide_eq_true_eq,Table.IsThr,h2,hh,true_and]
  rw [← middle_eq,← ub_eq,← bd_eq,Rat.cast_le,Rat.cast_lt]
include h2 in
lemma anch_eq : p.row.anc = some j ↔ p.a = j := by
  simp only [Record.row]
  split
  · simp;omega
  · simp

@[simp] lemma split_eq (j : ℕ) : (splitAt p j:ℝ) = tbl.ancG p.row.y j := by
  simp only [splitAt,Rat.cast_sub,Rat.cast_one,rat_eq,ub_eq];rfl
@[simp] lemma beta_eq (j : ℕ) : (beta p j:ℝ) = tbl.ancB p.row.y p.row.w j := by
  simp only [beta,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,rat_eq,split_eq,bd_eq];rfl
include h2 hl in
lemma base_eq : (anchorBase p j:ℝ) = tbl.zA p.row.y p.row.w j := by
  simp only [anchorBase,Rat.cast_div,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_add,
    beta_eq,rat_eq,portion_val j h2 hl,Table.zA]
lemma fee_base (ho : p.active = true) (G : Grid (mid p.row) p.row) (hg : G.Q = Grid.markers)
    (V : ℚ) : (fee p V:ℝ) = bill (G.plan tbl tbl_WF) 0 V := by
  have h := fee_some p ho G hg V 0
  rw [(G.plan tbl tbl_WF).d0,ite_self,sub_zero] at h
  exact h

include h2 hl in
lemma large_eq (hv : Valid p) :
    (largePrice j p:ℝ) = Menu.low (which p hv) j := by
  rw [Menu.low.eq_def,ite_eq_left (show j ≤ tbl.L from hl)]
  simp only [largePrice,← thresh_eq p h2 hl,anch_eq p h2]
  split
  · exact rat_eq _
  split
  · exact base_eq p h2 hl
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_add,rat_eq,
    portion_val j h2 hl]
  unfold which
  by_cases ho : p.active = true
  · let G := Grid.ten hv.valid (hv.extra ho).1 (hv.extra ho).2.1 (hv.extra ho).2.2.1 (hv.extra ho).2.2.2
    rw [dite_eq_left ho,fee_base p ho G rfl,fee_base p ho G rfl,ub_eq,Rat.cast_mul,
      Rat.cast_ofNat,ub_eq]
    rfl
  · rw [dite_eq_right ho,fee_none p (Bool.eq_false_iff.mpr ho),fee_none p (Bool.eq_false_iff.mpr ho),
      ub_eq,Rat.cast_mul,Rat.cast_ofNat,ub_eq]
    rfl
end C94.Temporal.Eval
