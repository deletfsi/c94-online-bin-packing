-- Modified for the 3,000-row C94 v1 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertMaster
public import C94.PricingCert
public import C94.CertG2Check0
public import C94.CertG2Check1
public import C94.CertG2Check2
public import C94.CertG2Check3
public import C94.CertG2Check4

/-!
# C94 G2 Pricing Certificate Assembly (`C94.CertG2`)

Chains 56 sliced regular base spans (372 slices) plus decomposed row 2999
across `C94.CertG2Check0`..`C94.CertG2Check4` via `G2SliceSpan_of_slice`, `G2Span_of_slices`,
`G2Span_of_chunkFast`, and `G2Span_trans` across `(0, 1/2)` outside `excludedSet`, then invokes
`c94_master` to prove the exact and rounded upper bounds on `Constant94a.C94` and the additive
bound for `C94.Cert.c94`.
-/

@[expose] public section

namespace C94.Cert

open Constant94a

def allMidPts : List ChunkPt :=
  midPts0 ++ [chkPt1] ++ midPts1 ++ [chkPt2] ++ midPts2 ++ [chkPt3] ++ midPts3 ++ [chkPt4] ++ midPts4

/-- The finite set of scenario boundary thresholds excluded by G2 across `(0, 1/2)`. -/
noncomputable def excludedSet : Finset ℝ :=
  (dualsList.map (fun r => (r.yn : ℝ) / r.yd)).toFinset ∪
    (allMidPts.map (fun cp => (cp.prevYn : ℝ) / cp.prevYd)).toFinset

/-- The verified G2 certificate covers every `t ∈ (0, 1/2) \ excludedSet` with target
ratio `(Rn : ℝ) / Rd`. -/
theorem hG2_all :
    ∀ t : ℝ, t ∉ excludedSet → 0 < t → t < 1 / 2 →
      ∃ rp : RowParams, RowValid tbl t rp ∧
        ∀ B : List Item, load B ≤ 1 → weightOf (wt tbl t rp) B ≤ (Rn : ℝ) / Rd := by
  have hinv0 := initSweepState_SweepInv checkAllRowsOK_ok checkEventsOK_ok
  have hidx0 : cp0.evIdx ≤ evList.length := by show 0 ≤ evList.length; exact Nat.zero_le _
  have hyd0 : 0 < cp0.prevYd := by show 0 < 1; exact Nat.one_pos
  have hdone0 : ∀ e ∈ evList.take cp0.evIdx, (e.bpn : ℝ) / e.bpd ≤ (cp0.prevYn : ℝ) / cp0.prevYd := by
    intro e he; simp [cp0] at he
  have hduals_mem : ∀ r ∈ dualsList, (r.yn : ℝ) / r.yd ∈ excludedSet := fun r hr =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hr))
  have hm_pt : ∀ cp, cp ∈ allMidPts → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun cp hcp =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem hcp))
  have hm0 : ∀ {cp}, cp ∈ midPts0 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or])
  have hm1 : ∀ {cp}, cp ∈ midPts1 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])
  have hm2 : ∀ {cp}, cp ∈ midPts2 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])
  have hm3 : ∀ {cp}, cp ∈ midPts3 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, true_or, or_true])
  have hm4 : ∀ {cp}, cp ∈ midPts4 → (cp.prevYn : ℝ) / cp.prevYd ∈ excludedSet := fun h =>
    hm_pt _ (by simp only [allMidPts, List.mem_append, h, or_true])
  have hmc1 : (chkPt1.prevYn : ℝ) / chkPt1.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have hmc2 : (chkPt2.prevYn : ℝ) / chkPt2.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have hmc3 : (chkPt3.prevYn : ℝ) / chkPt3.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have hmc4 : (chkPt4.prevYn : ℝ) / chkPt4.prevYd ∈ excludedSet :=
    hm_pt _ (by simp only [allMidPts, List.mem_append, List.mem_singleton, true_or, or_true])
  have sl : ∀ basePt off count, checkG2Slice basePt off count = true →
      G2SliceSpan excludedSet basePt off (off + count) := fun basePt off count h =>
    G2SliceSpan_of_slice checkAllRowsOK_ok evList_eq_data initSweep_eq_data hduals_mem basePt off count h
  have sT : ∀ {basePt a b c},
      G2SliceSpan excludedSet basePt a b → G2SliceSpan excludedSet basePt b c → 0 < b →
      G2SliceSpan excludedSet basePt a c := fun hab hbc hb =>
    G2SliceSpan_trans hb hduals_mem hab hbc
  have spS : ∀ basePt endPt,
      G2SliceSpan excludedSet basePt 0 (endPt.startIdx - basePt.startIdx) →
      checkG2EndPt basePt endPt = true → G2Span excludedSet basePt endPt := fun basePt endPt hs he =>
    G2Span_of_slices evList_eq_data initSweep_eq_data basePt endPt hs he
  have sp : ∀ a b, checkG2ChunkFast a b = true → G2Span excludedSet a b := fun a b h =>
    G2Span_of_chunkFast checkAllRowsOK_ok evList_eq_data initSweep_eq_data hduals_mem a b h
  have b0_0 : G2Span excludedSet cp0Data cp0_1 :=
    spS cp0Data cp0_1 (sT (sT (sl cp0Data 0 15 s0_0_0_ok) (sT (sl cp0Data 15 15 s0_0_1_ok) (sl cp0Data 30 15 s0_0_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0Data 45 15 s0_0_3_ok) (sl cp0Data 60 15 s0_0_4_ok) (by decide)) (sT (sl cp0Data 75 15 s0_0_5_ok) (sl cp0Data 90 10 s0_0_6_ok) (by decide)) (by decide)) (by decide)) e0_0_ok
  have b0_1 : G2Span excludedSet cp0_1 cp0_2 :=
    spS cp0_1 cp0_2 (sT (sT (sl cp0_1 0 15 s0_1_0_ok) (sT (sl cp0_1 15 15 s0_1_1_ok) (sl cp0_1 30 15 s0_1_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_1 45 15 s0_1_3_ok) (sl cp0_1 60 15 s0_1_4_ok) (by decide)) (sT (sl cp0_1 75 15 s0_1_5_ok) (sl cp0_1 90 10 s0_1_6_ok) (by decide)) (by decide)) (by decide)) e0_1_ok
  have b0_2 : G2Span excludedSet cp0_2 cp0_3 :=
    spS cp0_2 cp0_3 (sT (sT (sl cp0_2 0 15 s0_2_0_ok) (sT (sl cp0_2 15 15 s0_2_1_ok) (sl cp0_2 30 15 s0_2_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_2 45 15 s0_2_3_ok) (sl cp0_2 60 15 s0_2_4_ok) (by decide)) (sT (sl cp0_2 75 15 s0_2_5_ok) (sl cp0_2 90 10 s0_2_6_ok) (by decide)) (by decide)) (by decide)) e0_2_ok
  have b0_3 : G2Span excludedSet cp0_3 cp0_4 :=
    spS cp0_3 cp0_4 (sT (sT (sl cp0_3 0 15 s0_3_0_ok) (sT (sl cp0_3 15 15 s0_3_1_ok) (sl cp0_3 30 15 s0_3_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_3 45 15 s0_3_3_ok) (sl cp0_3 60 15 s0_3_4_ok) (by decide)) (sT (sl cp0_3 75 15 s0_3_5_ok) (sl cp0_3 90 10 s0_3_6_ok) (by decide)) (by decide)) (by decide)) e0_3_ok
  have b0_4 : G2Span excludedSet cp0_4 cp0_5 :=
    spS cp0_4 cp0_5 (sT (sT (sl cp0_4 0 15 s0_4_0_ok) (sT (sl cp0_4 15 15 s0_4_1_ok) (sl cp0_4 30 15 s0_4_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_4 45 15 s0_4_3_ok) (sl cp0_4 60 15 s0_4_4_ok) (by decide)) (sT (sl cp0_4 75 15 s0_4_5_ok) (sl cp0_4 90 10 s0_4_6_ok) (by decide)) (by decide)) (by decide)) e0_4_ok
  have b0_5 : G2Span excludedSet cp0_5 cp0_6 :=
    spS cp0_5 cp0_6 (sT (sT (sl cp0_5 0 15 s0_5_0_ok) (sT (sl cp0_5 15 15 s0_5_1_ok) (sl cp0_5 30 15 s0_5_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_5 45 15 s0_5_3_ok) (sl cp0_5 60 15 s0_5_4_ok) (by decide)) (sT (sl cp0_5 75 15 s0_5_5_ok) (sl cp0_5 90 10 s0_5_6_ok) (by decide)) (by decide)) (by decide)) e0_5_ok
  have b0_6 : G2Span excludedSet cp0_6 cp0_7 :=
    spS cp0_6 cp0_7 (sT (sT (sl cp0_6 0 15 s0_6_0_ok) (sT (sl cp0_6 15 15 s0_6_1_ok) (sl cp0_6 30 15 s0_6_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_6 45 15 s0_6_3_ok) (sl cp0_6 60 15 s0_6_4_ok) (by decide)) (sT (sl cp0_6 75 15 s0_6_5_ok) (sl cp0_6 90 10 s0_6_6_ok) (by decide)) (by decide)) (by decide)) e0_6_ok
  have b0_7 : G2Span excludedSet cp0_7 cp0_8 :=
    spS cp0_7 cp0_8 (sT (sT (sl cp0_7 0 15 s0_7_0_ok) (sT (sl cp0_7 15 15 s0_7_1_ok) (sl cp0_7 30 15 s0_7_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_7 45 15 s0_7_3_ok) (sl cp0_7 60 15 s0_7_4_ok) (by decide)) (sT (sl cp0_7 75 15 s0_7_5_ok) (sl cp0_7 90 10 s0_7_6_ok) (by decide)) (by decide)) (by decide)) e0_7_ok
  have b0_8 : G2Span excludedSet cp0_8 cp0_9 :=
    spS cp0_8 cp0_9 (sT (sT (sl cp0_8 0 15 s0_8_0_ok) (sT (sl cp0_8 15 15 s0_8_1_ok) (sl cp0_8 30 15 s0_8_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_8 45 15 s0_8_3_ok) (sl cp0_8 60 15 s0_8_4_ok) (by decide)) (sT (sl cp0_8 75 15 s0_8_5_ok) (sl cp0_8 90 10 s0_8_6_ok) (by decide)) (by decide)) (by decide)) e0_8_ok
  have b0_9 : G2Span excludedSet cp0_9 cp0_10 :=
    spS cp0_9 cp0_10 (sT (sT (sl cp0_9 0 15 s0_9_0_ok) (sT (sl cp0_9 15 15 s0_9_1_ok) (sl cp0_9 30 15 s0_9_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_9 45 15 s0_9_3_ok) (sl cp0_9 60 15 s0_9_4_ok) (by decide)) (sT (sl cp0_9 75 15 s0_9_5_ok) (sl cp0_9 90 10 s0_9_6_ok) (by decide)) (by decide)) (by decide)) e0_9_ok
  have b0_10 : G2Span excludedSet cp0_10 cp0_11 :=
    spS cp0_10 cp0_11 (sT (sT (sl cp0_10 0 15 s0_10_0_ok) (sT (sl cp0_10 15 15 s0_10_1_ok) (sl cp0_10 30 15 s0_10_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_10 45 15 s0_10_3_ok) (sl cp0_10 60 15 s0_10_4_ok) (by decide)) (sT (sl cp0_10 75 15 s0_10_5_ok) (sl cp0_10 90 10 s0_10_6_ok) (by decide)) (by decide)) (by decide)) e0_10_ok
  have b0_11 : G2Span excludedSet cp0_11 cp0_12 :=
    spS cp0_11 cp0_12 (sT (sT (sl cp0_11 0 15 s0_11_0_ok) (sT (sl cp0_11 15 15 s0_11_1_ok) (sl cp0_11 30 15 s0_11_2_ok) (by decide)) (by decide)) (sT (sT (sl cp0_11 45 15 s0_11_3_ok) (sl cp0_11 60 15 s0_11_4_ok) (by decide)) (sT (sl cp0_11 75 15 s0_11_5_ok) (sl cp0_11 90 10 s0_11_6_ok) (by decide)) (by decide)) (by decide)) e0_11_ok
  have b0_12 : G2Span excludedSet cp0_12 cp0_13 :=
    spS cp0_12 cp0_13 (sT (sT (sT (sl cp0_12 0 15 s0_12_0_ok) (sl cp0_12 15 15 s0_12_1_ok) (by decide)) (sT (sl cp0_12 30 15 s0_12_2_ok) (sl cp0_12 45 15 s0_12_3_ok) (by decide)) (by decide)) (sT (sT (sl cp0_12 60 15 s0_12_4_ok) (sl cp0_12 75 12 s0_12_5_ok) (by decide)) (sT (sl cp0_12 87 6 s0_12_6_ok) (sT (sl cp0_12 93 4 s0_12_7_ok) (sl cp0_12 97 3 s0_12_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e0_12_ok
  have b0_13 : G2Span excludedSet cp0_13 chkPt1 :=
    spS cp0_13 chkPt1 (sT (sl cp0_13 0 2 s0_13_0_ok) (sl cp0_13 2 1 s0_13_1_ok) (by decide)) e0_13_ok
  have h0 : G2Span excludedSet cp0Data chkPt1 :=
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or]))
      b0_0 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_1 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_2 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_3 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_4 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_5 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_6 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_7 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_8 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_9 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_10 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_11 <|
    G2Span_trans (hm0 (by simp only [midPts0, List.mem_cons, true_or, or_true]))
      b0_12 b0_13
  rw [cp0Data_eq_cp0 initSweep_eq_data] at h0
  have b1_0 : G2Span excludedSet chkPt1 cp1_1 :=
    spS chkPt1 cp1_1 (sT (sT (sT (sl chkPt1 0 2 s1_0_0_ok) (sT (sl chkPt1 2 2 s1_0_1_ok) (sl chkPt1 4 15 s1_0_2_ok) (by decide)) (by decide)) (sT (sl chkPt1 19 15 s1_0_3_ok) (sT (sl chkPt1 34 4 s1_0_4_ok) (sl chkPt1 38 2 s1_0_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl chkPt1 40 9 s1_0_6_ok) (sT (sl chkPt1 49 13 s1_0_7_ok) (sl chkPt1 62 2 s1_0_8_ok) (by decide)) (by decide)) (sT (sT (sl chkPt1 64 1 s1_0_9_ok) (sl chkPt1 65 1 s1_0_10_ok) (by decide)) (sT (sl chkPt1 66 1 s1_0_11_ok) (sl chkPt1 67 1 s1_0_12_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_0_ok
  have b1_1 : G2Span excludedSet cp1_1 cp1_2 :=
    spS cp1_1 cp1_2 (sT (sT (sT (sT (sl cp1_1 0 1 s1_1_0_ok) (sl cp1_1 1 1 s1_1_1_ok) (by decide)) (sT (sl cp1_1 2 3 s1_1_2_ok) (sl cp1_1 5 15 s1_1_3_ok) (by decide)) (by decide)) (sT (sT (sl cp1_1 20 15 s1_1_4_ok) (sl cp1_1 35 15 s1_1_5_ok) (by decide)) (sT (sl cp1_1 50 5 s1_1_6_ok) (sl cp1_1 55 1 s1_1_7_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp1_1 56 1 s1_1_8_ok) (sl cp1_1 57 1 s1_1_9_ok) (by decide)) (sT (sl cp1_1 58 1 s1_1_10_ok) (sl cp1_1 59 1 s1_1_11_ok) (by decide)) (by decide)) (sT (sT (sl cp1_1 60 1 s1_1_12_ok) (sl cp1_1 61 1 s1_1_13_ok) (by decide)) (sT (sl cp1_1 62 4 s1_1_14_ok) (sl cp1_1 66 1 s1_1_15_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_1_ok
  have b1_2 : G2Span excludedSet cp1_2 cp1_3 :=
    spS cp1_2 cp1_3 (sT (sT (sT (sl cp1_2 0 15 s1_2_0_ok) (sl cp1_2 15 15 s1_2_1_ok) (by decide)) (sT (sl cp1_2 30 6 s1_2_2_ok) (sl cp1_2 36 15 s1_2_3_ok) (by decide)) (by decide)) (sT (sT (sl cp1_2 51 10 s1_2_4_ok) (sl cp1_2 61 13 s1_2_5_ok) (by decide)) (sT (sl cp1_2 74 15 s1_2_6_ok) (sl cp1_2 89 11 s1_2_7_ok) (by decide)) (by decide)) (by decide)) e1_2_ok
  have b1_3 : G2Span excludedSet cp1_3 cp1_4 :=
    spS cp1_3 cp1_4 (sT (sT (sT (sl cp1_3 0 15 s1_3_0_ok) (sT (sl cp1_3 15 15 s1_3_1_ok) (sl cp1_3 30 11 s1_3_2_ok) (by decide)) (by decide)) (sT (sl cp1_3 41 7 s1_3_3_ok) (sT (sl cp1_3 48 1 s1_3_4_ok) (sl cp1_3 49 1 s1_3_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp1_3 50 1 s1_3_6_ok) (sT (sl cp1_3 51 1 s1_3_7_ok) (sl cp1_3 52 1 s1_3_8_ok) (by decide)) (by decide)) (sT (sl cp1_3 53 1 s1_3_9_ok) (sT (sl cp1_3 54 1 s1_3_10_ok) (sl cp1_3 55 12 s1_3_11_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_3_ok
  have b1_4 : G2Span excludedSet cp1_4 cp1_5 :=
    spS cp1_4 cp1_5 (sT (sT (sT (sl cp1_4 0 6 s1_4_0_ok) (sT (sl cp1_4 6 4 s1_4_1_ok) (sl cp1_4 10 15 s1_4_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_4 25 15 s1_4_3_ok) (sl cp1_4 40 15 s1_4_4_ok) (by decide)) (sT (sl cp1_4 55 15 s1_4_5_ok) (sl cp1_4 70 4 s1_4_6_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp1_4 74 1 s1_4_7_ok) (sl cp1_4 75 1 s1_4_8_ok) (by decide)) (sT (sl cp1_4 76 1 s1_4_9_ok) (sl cp1_4 77 1 s1_4_10_ok) (by decide)) (by decide)) (sT (sT (sl cp1_4 78 1 s1_4_11_ok) (sl cp1_4 79 4 s1_4_12_ok) (by decide)) (sT (sl cp1_4 83 1 s1_4_13_ok) (sl cp1_4 84 1 s1_4_14_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_4_ok
  have b1_5 : G2Span excludedSet cp1_5 cp1_6 :=
    spS cp1_5 cp1_6 (sT (sT (sl cp1_5 0 1 s1_5_0_ok) (sl cp1_5 1 1 s1_5_1_ok) (by decide)) (sT (sl cp1_5 2 1 s1_5_2_ok) (sl cp1_5 3 1 s1_5_3_ok) (by decide)) (by decide)) e1_5_ok
  have b1_6 : G2Span excludedSet cp1_6 cp1_7 :=
    spS cp1_6 cp1_7 (sT (sl cp1_6 0 1 s1_6_0_ok) (sl cp1_6 1 1 s1_6_1_ok) (by decide)) e1_6_ok
  have b1_7 : G2Span excludedSet cp1_7 chkPt2 :=
    spS cp1_7 chkPt2 (sl cp1_7 0 1 s1_7_0_ok) e1_7_ok
  have h1 : G2Span excludedSet chkPt1 chkPt2 :=
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or]))
      b1_0 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_1 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_2 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_3 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_4 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_5 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_6 b1_7
  have b2_0 : G2Span excludedSet chkPt2 cp2_1 :=
    spS chkPt2 cp2_1 (sT (sT (sT (sl chkPt2 0 1 s2_0_0_ok) (sl chkPt2 1 1 s2_0_1_ok) (by decide)) (sT (sl chkPt2 2 1 s2_0_2_ok) (sl chkPt2 3 1 s2_0_3_ok) (by decide)) (by decide)) (sT (sT (sl chkPt2 4 1 s2_0_4_ok) (sl chkPt2 5 1 s2_0_5_ok) (by decide)) (sT (sl chkPt2 6 1 s2_0_6_ok) (sl chkPt2 7 1 s2_0_7_ok) (by decide)) (by decide)) (by decide)) e2_0_ok
  have b2_1 : G2Span excludedSet cp2_1 cp2_2 :=
    spS cp2_1 cp2_2 (sT (sT (sT (sl cp2_1 0 1 s2_1_0_ok) (sl cp2_1 1 1 s2_1_1_ok) (by decide)) (sT (sl cp2_1 2 1 s2_1_2_ok) (sl cp2_1 3 1 s2_1_3_ok) (by decide)) (by decide)) (sT (sT (sl cp2_1 4 1 s2_1_4_ok) (sl cp2_1 5 1 s2_1_5_ok) (by decide)) (sT (sl cp2_1 6 1 s2_1_6_ok) (sT (sl cp2_1 7 1 s2_1_7_ok) (sl cp2_1 8 1 s2_1_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e2_1_ok
  have b2_2 : G2Span excludedSet cp2_2 cp2_3 :=
    spS cp2_2 cp2_3 (sT (sT (sT (sl cp2_2 0 1 s2_2_0_ok) (sl cp2_2 1 1 s2_2_1_ok) (by decide)) (sT (sl cp2_2 2 1 s2_2_2_ok) (sl cp2_2 3 1 s2_2_3_ok) (by decide)) (by decide)) (sT (sT (sl cp2_2 4 1 s2_2_4_ok) (sl cp2_2 5 1 s2_2_5_ok) (by decide)) (sT (sl cp2_2 6 1 s2_2_6_ok) (sT (sl cp2_2 7 1 s2_2_7_ok) (sl cp2_2 8 1 s2_2_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e2_2_ok
  have b2_3 : G2Span excludedSet cp2_3 cp2_4 :=
    spS cp2_3 cp2_4 (sT (sT (sT (sl cp2_3 0 11 s2_3_0_ok) (sl cp2_3 11 9 s2_3_1_ok) (by decide)) (sT (sl cp2_3 20 2 s2_3_2_ok) (sT (sl cp2_3 22 1 s2_3_3_ok) (sl cp2_3 23 2 s2_3_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp2_3 25 1 s2_3_5_ok) (sl cp2_3 26 7 s2_3_6_ok) (by decide)) (sT (sl cp2_3 33 4 s2_3_7_ok) (sT (sl cp2_3 37 2 s2_3_8_ok) (sl cp2_3 39 1 s2_3_9_ok) (by decide)) (by decide)) (by decide)) (by decide)) e2_3_ok
  have b2_4 : G2Span excludedSet cp2_4 cp2_5 :=
    spS cp2_4 cp2_5 (sT (sT (sl cp2_4 0 1 s2_4_0_ok) (sl cp2_4 1 1 s2_4_1_ok) (by decide)) (sT (sl cp2_4 2 1 s2_4_2_ok) (sl cp2_4 3 1 s2_4_3_ok) (by decide)) (by decide)) e2_4_ok
  have b2_5 : G2Span excludedSet cp2_5 cp2_6 :=
    spS cp2_5 cp2_6 (sT (sl cp2_5 0 1 s2_5_0_ok) (sl cp2_5 1 1 s2_5_1_ok) (by decide)) e2_5_ok
  have b2_6 : G2Span excludedSet cp2_6 cp2_7 :=
    spS cp2_6 cp2_7 (sT (sl cp2_6 0 1 s2_6_0_ok) (sl cp2_6 1 1 s2_6_1_ok) (by decide)) e2_6_ok
  have b2_7 : G2Span excludedSet cp2_7 cp2_8 :=
    spS cp2_7 cp2_8 (sT (sl cp2_7 0 1 s2_7_0_ok) (sl cp2_7 1 1 s2_7_1_ok) (by decide)) e2_7_ok
  have b2_8 : G2Span excludedSet cp2_8 chkPt3 :=
    spS cp2_8 chkPt3 (sT (sl cp2_8 0 1 s2_8_0_ok) (sl cp2_8 1 1 s2_8_1_ok) (by decide)) e2_8_ok
  have h2 : G2Span excludedSet chkPt2 chkPt3 :=
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or]))
      b2_0 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_1 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_2 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_3 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_4 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_5 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_6 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_7 b2_8
  have b3_0 : G2Span excludedSet chkPt3 cp3_1 :=
    spS chkPt3 cp3_1 (sl chkPt3 0 1 s3_0_0_ok) e3_0_ok
  have b3_1 : G2Span excludedSet cp3_1 cp3_2 :=
    spS cp3_1 cp3_2 (sl cp3_1 0 1 s3_1_0_ok) e3_1_ok
  have b3_2 : G2Span excludedSet cp3_2 cp3_3 :=
    spS cp3_2 cp3_3 (sl cp3_2 0 1 s3_2_0_ok) e3_2_ok
  have b3_3 : G2Span excludedSet cp3_3 cp3_4 :=
    spS cp3_3 cp3_4 (sl cp3_3 0 1 s3_3_0_ok) e3_3_ok
  have b3_4 : G2Span excludedSet cp3_4 cp3_5 :=
    spS cp3_4 cp3_5 (sl cp3_4 0 1 s3_4_0_ok) e3_4_ok
  have b3_5 : G2Span excludedSet cp3_5 cp3_6 :=
    spS cp3_5 cp3_6 (sl cp3_5 0 1 s3_5_0_ok) e3_5_ok
  have b3_6 : G2Span excludedSet cp3_6 cp3_7 :=
    spS cp3_6 cp3_7 (sl cp3_6 0 1 s3_6_0_ok) e3_6_ok
  have b3_7 : G2Span excludedSet cp3_7 cp3_8 :=
    spS cp3_7 cp3_8 (sl cp3_7 0 1 s3_7_0_ok) e3_7_ok
  have b3_8 : G2Span excludedSet cp3_8 cp3_9 :=
    spS cp3_8 cp3_9 (sT (sT (sT (sl cp3_8 0 1 s3_8_0_ok) (sl cp3_8 1 2 s3_8_1_ok) (by decide)) (sT (sl cp3_8 3 1 s3_8_2_ok) (sl cp3_8 4 15 s3_8_3_ok) (by decide)) (by decide)) (sT (sT (sl cp3_8 19 15 s3_8_4_ok) (sl cp3_8 34 15 s3_8_5_ok) (by decide)) (sT (sl cp3_8 49 15 s3_8_6_ok) (sl cp3_8 64 8 s3_8_7_ok) (by decide)) (by decide)) (by decide)) e3_8_ok
  have b3_9 : G2Span excludedSet cp3_9 cp3_10 :=
    spS cp3_9 cp3_10 (sT (sT (sT (sl cp3_9 0 1 s3_9_0_ok) (sl cp3_9 1 1 s3_9_1_ok) (by decide)) (sT (sl cp3_9 2 1 s3_9_2_ok) (sT (sl cp3_9 3 3 s3_9_3_ok) (sl cp3_9 6 15 s3_9_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp3_9 21 15 s3_9_5_ok) (sT (sl cp3_9 36 15 s3_9_6_ok) (sl cp3_9 51 15 s3_9_7_ok) (by decide)) (by decide)) (sT (sl cp3_9 66 15 s3_9_8_ok) (sT (sl cp3_9 81 15 s3_9_9_ok) (sl cp3_9 96 4 s3_9_10_ok) (by decide)) (by decide)) (by decide)) (by decide)) e3_9_ok
  have b3_10 : G2Span excludedSet cp3_10 cp3_11 :=
    spS cp3_10 cp3_11 (sT (sT (sT (sl cp3_10 0 15 s3_10_0_ok) (sl cp3_10 15 15 s3_10_1_ok) (by decide)) (sT (sl cp3_10 30 15 s3_10_2_ok) (sl cp3_10 45 15 s3_10_3_ok) (by decide)) (by decide)) (sT (sT (sl cp3_10 60 15 s3_10_4_ok) (sl cp3_10 75 15 s3_10_5_ok) (by decide)) (sT (sl cp3_10 90 7 s3_10_6_ok) (sl cp3_10 97 3 s3_10_7_ok) (by decide)) (by decide)) (by decide)) e3_10_ok
  have b3_11 : G2Span excludedSet cp3_11 cp3_12 :=
    spS cp3_11 cp3_12 (sT (sT (sT (sl cp3_11 0 6 s3_11_0_ok) (sl cp3_11 6 15 s3_11_1_ok) (by decide)) (sT (sl cp3_11 21 15 s3_11_2_ok) (sl cp3_11 36 15 s3_11_3_ok) (by decide)) (by decide)) (sT (sT (sl cp3_11 51 15 s3_11_4_ok) (sl cp3_11 66 15 s3_11_5_ok) (by decide)) (sT (sl cp3_11 81 15 s3_11_6_ok) (sl cp3_11 96 4 s3_11_7_ok) (by decide)) (by decide)) (by decide)) e3_11_ok
  have b3_12 : G2Span excludedSet cp3_12 chkPt4 :=
    spS cp3_12 chkPt4 (sT (sl cp3_12 0 15 s3_12_0_ok) (sT (sl cp3_12 15 15 s3_12_1_ok) (sl cp3_12 30 10 s3_12_2_ok) (by decide)) (by decide)) e3_12_ok
  have h3 : G2Span excludedSet chkPt3 chkPt4 :=
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or]))
      b3_0 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_1 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_2 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_3 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_4 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_5 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_6 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_7 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_8 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_9 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_10 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_11 b3_12
  have b4_0 : G2Span excludedSet chkPt4 cp4_1 :=
    spS chkPt4 cp4_1 (sT (sT (sl chkPt4 0 15 s4_0_0_ok) (sT (sl chkPt4 15 15 s4_0_1_ok) (sl chkPt4 30 15 s4_0_2_ok) (by decide)) (by decide)) (sT (sl chkPt4 45 15 s4_0_3_ok) (sT (sl chkPt4 60 15 s4_0_4_ok) (sl chkPt4 75 5 s4_0_5_ok) (by decide)) (by decide)) (by decide)) e4_0_ok
  have b4_1 : G2Span excludedSet cp4_1 cp4_2 :=
    spS cp4_1 cp4_2 (sT (sT (sl cp4_1 0 15 s4_1_0_ok) (sT (sl cp4_1 15 15 s4_1_1_ok) (sl cp4_1 30 15 s4_1_2_ok) (by decide)) (by decide)) (sT (sl cp4_1 45 15 s4_1_3_ok) (sT (sl cp4_1 60 15 s4_1_4_ok) (sl cp4_1 75 5 s4_1_5_ok) (by decide)) (by decide)) (by decide)) e4_1_ok
  have b4_2 : G2Span excludedSet cp4_2 cp4_3 :=
    spS cp4_2 cp4_3 (sT (sT (sl cp4_2 0 15 s4_2_0_ok) (sT (sl cp4_2 15 15 s4_2_1_ok) (sl cp4_2 30 15 s4_2_2_ok) (by decide)) (by decide)) (sT (sl cp4_2 45 15 s4_2_3_ok) (sT (sl cp4_2 60 15 s4_2_4_ok) (sl cp4_2 75 5 s4_2_5_ok) (by decide)) (by decide)) (by decide)) e4_2_ok
  have b4_3 : G2Span excludedSet cp4_3 cp4_4 :=
    spS cp4_3 cp4_4 (sT (sT (sl cp4_3 0 15 s4_3_0_ok) (sT (sl cp4_3 15 15 s4_3_1_ok) (sl cp4_3 30 15 s4_3_2_ok) (by decide)) (by decide)) (sT (sl cp4_3 45 15 s4_3_3_ok) (sT (sl cp4_3 60 15 s4_3_4_ok) (sl cp4_3 75 5 s4_3_5_ok) (by decide)) (by decide)) (by decide)) e4_3_ok
  have b4_4 : G2Span excludedSet cp4_4 cp4_5 :=
    spS cp4_4 cp4_5 (sT (sT (sl cp4_4 0 15 s4_4_0_ok) (sT (sl cp4_4 15 15 s4_4_1_ok) (sl cp4_4 30 15 s4_4_2_ok) (by decide)) (by decide)) (sT (sl cp4_4 45 15 s4_4_3_ok) (sT (sl cp4_4 60 15 s4_4_4_ok) (sl cp4_4 75 5 s4_4_5_ok) (by decide)) (by decide)) (by decide)) e4_4_ok
  have b4_5 : G2Span excludedSet cp4_5 cp4_6 :=
    spS cp4_5 cp4_6 (sT (sT (sl cp4_5 0 15 s4_5_0_ok) (sT (sl cp4_5 15 15 s4_5_1_ok) (sl cp4_5 30 15 s4_5_2_ok) (by decide)) (by decide)) (sT (sl cp4_5 45 15 s4_5_3_ok) (sT (sl cp4_5 60 15 s4_5_4_ok) (sl cp4_5 75 5 s4_5_5_ok) (by decide)) (by decide)) (by decide)) e4_5_ok
  have b4_6 : G2Span excludedSet cp4_6 cp4_7 :=
    spS cp4_6 cp4_7 (sT (sT (sl cp4_6 0 15 s4_6_0_ok) (sT (sl cp4_6 15 15 s4_6_1_ok) (sl cp4_6 30 15 s4_6_2_ok) (by decide)) (by decide)) (sT (sl cp4_6 45 15 s4_6_3_ok) (sT (sl cp4_6 60 15 s4_6_4_ok) (sl cp4_6 75 5 s4_6_5_ok) (by decide)) (by decide)) (by decide)) e4_6_ok
  have b4_7 : G2Span excludedSet cp4_7 cp4_8 :=
    spS cp4_7 cp4_8 (sT (sT (sl cp4_7 0 15 s4_7_0_ok) (sT (sl cp4_7 15 15 s4_7_1_ok) (sl cp4_7 30 15 s4_7_2_ok) (by decide)) (by decide)) (sT (sl cp4_7 45 15 s4_7_3_ok) (sT (sl cp4_7 60 15 s4_7_4_ok) (sl cp4_7 75 5 s4_7_5_ok) (by decide)) (by decide)) (by decide)) e4_7_ok
  have b4_8 : G2Span excludedSet cp4_8 cp4_9 :=
    spS cp4_8 cp4_9 (sT (sT (sl cp4_8 0 15 s4_8_0_ok) (sT (sl cp4_8 15 15 s4_8_1_ok) (sl cp4_8 30 15 s4_8_2_ok) (by decide)) (by decide)) (sT (sl cp4_8 45 15 s4_8_3_ok) (sT (sl cp4_8 60 15 s4_8_4_ok) (sl cp4_8 75 5 s4_8_5_ok) (by decide)) (by decide)) (by decide)) e4_8_ok
  have b4_9 : G2Span excludedSet cp4_9 cp4_10 :=
    spS cp4_9 cp4_10 (sT (sT (sT (sT (sl cp4_9 0 10 s4_9_0_ok) (sT (sl cp4_9 10 5 s4_9_1_ok) (sl cp4_9 15 4 s4_9_2_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 19 3 s4_9_3_ok) (sl cp4_9 22 3 s4_9_4_ok) (by decide)) (sT (sl cp4_9 25 2 s4_9_5_ok) (sl cp4_9 27 2 s4_9_6_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_9 29 2 s4_9_7_ok) (sl cp4_9 31 2 s4_9_8_ok) (by decide)) (sT (sl cp4_9 33 2 s4_9_9_ok) (sl cp4_9 35 2 s4_9_10_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 37 1 s4_9_11_ok) (sl cp4_9 38 1 s4_9_12_ok) (by decide)) (sT (sl cp4_9 39 1 s4_9_13_ok) (sl cp4_9 40 1 s4_9_14_ok) (by decide)) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sT (sl cp4_9 41 1 s4_9_15_ok) (sl cp4_9 42 1 s4_9_16_ok) (by decide)) (sT (sl cp4_9 43 1 s4_9_17_ok) (sl cp4_9 44 1 s4_9_18_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 45 1 s4_9_19_ok) (sl cp4_9 46 1 s4_9_20_ok) (by decide)) (sT (sl cp4_9 47 1 s4_9_21_ok) (sl cp4_9 48 1 s4_9_22_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_9 49 1 s4_9_23_ok) (sl cp4_9 50 1 s4_9_24_ok) (by decide)) (sT (sl cp4_9 51 1 s4_9_25_ok) (sl cp4_9 52 1 s4_9_26_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 53 1 s4_9_27_ok) (sl cp4_9 54 1 s4_9_28_ok) (by decide)) (sT (sl cp4_9 55 1 s4_9_29_ok) (sl cp4_9 56 1 s4_9_30_ok) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) e4_9_ok
  have b4_10 : G2Span excludedSet cp4_10 cp4_11 :=
    spS cp4_10 cp4_11 (sT (sT (sT (sT (sl cp4_10 0 1 s4_10_0_ok) (sl cp4_10 1 1 s4_10_1_ok) (by decide)) (sT (sl cp4_10 2 1 s4_10_2_ok) (sT (sl cp4_10 3 1 s4_10_3_ok) (sl cp4_10 4 1 s4_10_4_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_10 5 1 s4_10_5_ok) (sT (sl cp4_10 6 1 s4_10_6_ok) (sl cp4_10 7 1 s4_10_7_ok) (by decide)) (by decide)) (sT (sl cp4_10 8 1 s4_10_8_ok) (sT (sl cp4_10 9 1 s4_10_9_ok) (sl cp4_10 10 1 s4_10_10_ok) (by decide)) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_10 11 1 s4_10_11_ok) (sl cp4_10 12 1 s4_10_12_ok) (by decide)) (sT (sl cp4_10 13 1 s4_10_13_ok) (sT (sl cp4_10 14 1 s4_10_14_ok) (sl cp4_10 15 1 s4_10_15_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_10 16 1 s4_10_16_ok) (sT (sl cp4_10 17 1 s4_10_17_ok) (sl cp4_10 18 1 s4_10_18_ok) (by decide)) (by decide)) (sT (sl cp4_10 19 1 s4_10_19_ok) (sT (sl cp4_10 20 1 s4_10_20_ok) (sl cp4_10 21 1 s4_10_21_ok) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) e4_10_ok
  have b4_11 : G2Span excludedSet cp4_11 cp4_last :=
    spS cp4_11 cp4_last (sT (sT (sl cp4_11 0 1 s4_11_0_ok) (sl cp4_11 1 1 s4_11_1_ok) (by decide)) (sT (sl cp4_11 2 1 s4_11_2_ok) (sT (sl cp4_11 3 1 s4_11_3_ok) (sl cp4_11 4 1 s4_11_4_ok) (by decide)) (by decide)) (by decide)) e4_11_ok
  have b4_last : G2Span excludedSet cp4_last chkPt5 := sp _ _ row2999_ok
  have h4 : G2Span excludedSet chkPt4 chkPt5 :=
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or]))
      b4_0 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_1 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_2 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_3 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_4 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_5 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_6 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_7 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_8 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_9 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_10 <|
    G2Span_trans (hm4 (by simp only [midPts4, List.mem_cons, true_or, or_true]))
      b4_11 b4_last
  have hAll : G2Span excludedSet cp0 chkPt5 :=
    G2Span_trans hmc1 h0 <|
    G2Span_trans hmc2 h1 <|
    G2Span_trans hmc3 h2 <|
    G2Span_trans hmc4 h3 h4
  obtain ⟨_, _, _, _, _, _, hcov⟩ := hAll initSweepState applyChunkPt_cp0 hinv0 hidx0 hyd0 hdone0
  have hcp0_y : (cp0.prevYn : ℝ) / cp0.prevYd = 0 := by
    show ((0 : Nat) : ℝ) / (1 : Nat) = 0; norm_num
  have hcp5_y : (chkPt5.prevYn : ℝ) / chkPt5.prevYd = 1 / 2 := by
    show ((1 : Nat) : ℝ) / (2 : Nat) = 1 / 2; norm_num
  intro t htE ht0 ht12
  exact hcov t (by rw [hcp0_y]; exact ht0) (by rw [hcp5_y]; exact ht12) htE

private lemma Rn_Rd_eq :
    (Rn : ℝ) / Rd =
      (215804999603163010344655795221312874335222354884581207573 : ℝ) /
        137420436989593456794982737720539207538000000000000000000 := by
  unfold Rn Rd; norm_num

theorem c94_additive_exact :
    c94.AdditiveBound
      ((215804999603163010344655795221312874335222354884581207573 : ℝ) /
        137420436989593456794982737720539207538000000000000000000) 8778 := by
  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.1
  rwa [Rn_Rd_eq] at h

theorem c94_le_exact_proof :
    C94 ≤ (((215804999603163010344655795221312874335222354884581207573 : ℝ) /
      137420436989593456794982737720539207538000000000000000000 : ℝ) : EReal) := by
  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.2
  rw [Rn_Rd_eq] at h
  exact le_trans (iInf₂_le c94 c94_feasible) h

theorem c94_le_1570399602350_proof :
    C94 ≤ (((1570399602350 : ℝ) / 1000000000000 : ℝ) : EReal) := by
  refine le_trans c94_le_exact_proof ?_
  exact EReal.coe_le_coe_iff.mpr (by norm_num)

end C94.Cert
