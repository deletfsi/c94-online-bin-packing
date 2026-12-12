-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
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

Chains 65 sliced regular base spans (422 slices) plus decomposed row 2999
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
  have b0_8 : G2Span excludedSet cp0_8 chkPt1 :=
    spS cp0_8 chkPt1 (sT (sl cp0_8 0 15 s0_8_0_ok) (sT (sl cp0_8 15 15 s0_8_1_ok) (sl cp0_8 30 10 s0_8_2_ok) (by decide)) (by decide)) e0_8_ok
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
      b0_7 b0_8
  rw [cp0Data_eq_cp0 initSweep_eq_data] at h0
  have b1_0 : G2Span excludedSet chkPt1 cp1_1 :=
    spS chkPt1 cp1_1 (sT (sT (sl chkPt1 0 15 s1_0_0_ok) (sT (sl chkPt1 15 15 s1_0_1_ok) (sl chkPt1 30 15 s1_0_2_ok) (by decide)) (by decide)) (sT (sT (sl chkPt1 45 15 s1_0_3_ok) (sl chkPt1 60 15 s1_0_4_ok) (by decide)) (sT (sl chkPt1 75 15 s1_0_5_ok) (sl chkPt1 90 10 s1_0_6_ok) (by decide)) (by decide)) (by decide)) e1_0_ok
  have b1_1 : G2Span excludedSet cp1_1 cp1_2 :=
    spS cp1_1 cp1_2 (sT (sT (sl cp1_1 0 15 s1_1_0_ok) (sT (sl cp1_1 15 15 s1_1_1_ok) (sl cp1_1 30 15 s1_1_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_1 45 15 s1_1_3_ok) (sl cp1_1 60 15 s1_1_4_ok) (by decide)) (sT (sl cp1_1 75 15 s1_1_5_ok) (sl cp1_1 90 10 s1_1_6_ok) (by decide)) (by decide)) (by decide)) e1_1_ok
  have b1_2 : G2Span excludedSet cp1_2 cp1_3 :=
    spS cp1_2 cp1_3 (sT (sT (sl cp1_2 0 15 s1_2_0_ok) (sT (sl cp1_2 15 15 s1_2_1_ok) (sl cp1_2 30 15 s1_2_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_2 45 15 s1_2_3_ok) (sl cp1_2 60 15 s1_2_4_ok) (by decide)) (sT (sl cp1_2 75 15 s1_2_5_ok) (sl cp1_2 90 10 s1_2_6_ok) (by decide)) (by decide)) (by decide)) e1_2_ok
  have b1_3 : G2Span excludedSet cp1_3 cp1_4 :=
    spS cp1_3 cp1_4 (sT (sT (sl cp1_3 0 15 s1_3_0_ok) (sT (sl cp1_3 15 15 s1_3_1_ok) (sl cp1_3 30 15 s1_3_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_3 45 15 s1_3_3_ok) (sl cp1_3 60 15 s1_3_4_ok) (by decide)) (sT (sl cp1_3 75 15 s1_3_5_ok) (sl cp1_3 90 10 s1_3_6_ok) (by decide)) (by decide)) (by decide)) e1_3_ok
  have b1_4 : G2Span excludedSet cp1_4 cp1_5 :=
    spS cp1_4 cp1_5 (sT (sT (sT (sl cp1_4 0 15 s1_4_0_ok) (sT (sl cp1_4 15 15 s1_4_1_ok) (sl cp1_4 30 3 s1_4_2_ok) (by decide)) (by decide)) (sT (sl cp1_4 33 2 s1_4_3_ok) (sT (sl cp1_4 35 1 s1_4_4_ok) (sl cp1_4 36 1 s1_4_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp1_4 37 1 s1_4_6_ok) (sT (sl cp1_4 38 1 s1_4_7_ok) (sl cp1_4 39 1 s1_4_8_ok) (by decide)) (by decide)) (sT (sl cp1_4 40 1 s1_4_9_ok) (sT (sl cp1_4 41 1 s1_4_10_ok) (sl cp1_4 42 1 s1_4_11_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_4_ok
  have b1_5 : G2Span excludedSet cp1_5 cp1_6 :=
    spS cp1_5 cp1_6 (sT (sT (sT (sl cp1_5 0 1 s1_5_0_ok) (sl cp1_5 1 1 s1_5_1_ok) (by decide)) (sT (sl cp1_5 2 1 s1_5_2_ok) (sl cp1_5 3 6 s1_5_3_ok) (by decide)) (by decide)) (sT (sT (sl cp1_5 9 6 s1_5_4_ok) (sl cp1_5 15 3 s1_5_5_ok) (by decide)) (sT (sl cp1_5 18 2 s1_5_6_ok) (sT (sl cp1_5 20 2 s1_5_7_ok) (sl cp1_5 22 1 s1_5_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_5_ok
  have b1_6 : G2Span excludedSet cp1_6 cp1_7 :=
    spS cp1_6 cp1_7 (sT (sT (sT (sl cp1_6 0 15 s1_6_0_ok) (sT (sl cp1_6 15 15 s1_6_1_ok) (sl cp1_6 30 4 s1_6_2_ok) (by decide)) (by decide)) (sT (sl cp1_6 34 3 s1_6_3_ok) (sT (sl cp1_6 37 9 s1_6_4_ok) (sl cp1_6 46 11 s1_6_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp1_6 57 3 s1_6_6_ok) (sT (sl cp1_6 60 1 s1_6_7_ok) (sl cp1_6 61 1 s1_6_8_ok) (by decide)) (by decide)) (sT (sT (sl cp1_6 62 1 s1_6_9_ok) (sl cp1_6 63 1 s1_6_10_ok) (by decide)) (sT (sl cp1_6 64 1 s1_6_11_ok) (sl cp1_6 65 1 s1_6_12_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_6_ok
  have b1_7 : G2Span excludedSet cp1_7 cp1_8 :=
    spS cp1_7 cp1_8 (sT (sT (sT (sl cp1_7 0 1 s1_7_0_ok) (sT (sl cp1_7 1 1 s1_7_1_ok) (sl cp1_7 2 15 s1_7_2_ok) (by decide)) (by decide)) (sT (sT (sl cp1_7 17 15 s1_7_3_ok) (sl cp1_7 32 15 s1_7_4_ok) (by decide)) (sT (sl cp1_7 47 7 s1_7_5_ok) (sl cp1_7 54 1 s1_7_6_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp1_7 55 1 s1_7_7_ok) (sl cp1_7 56 1 s1_7_8_ok) (by decide)) (sT (sl cp1_7 57 1 s1_7_9_ok) (sl cp1_7 58 1 s1_7_10_ok) (by decide)) (by decide)) (sT (sT (sl cp1_7 59 1 s1_7_11_ok) (sl cp1_7 60 1 s1_7_12_ok) (by decide)) (sT (sl cp1_7 61 2 s1_7_13_ok) (sl cp1_7 63 2 s1_7_14_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_7_ok
  have b1_8 : G2Span excludedSet cp1_8 cp1_9 :=
    spS cp1_8 cp1_9 (sT (sT (sT (sl cp1_8 0 6 s1_8_0_ok) (sl cp1_8 6 15 s1_8_1_ok) (by decide)) (sT (sl cp1_8 21 13 s1_8_2_ok) (sl cp1_8 34 8 s1_8_3_ok) (by decide)) (by decide)) (sT (sT (sl cp1_8 42 15 s1_8_4_ok) (sl cp1_8 57 6 s1_8_5_ok) (by decide)) (sT (sl cp1_8 63 15 s1_8_6_ok) (sT (sl cp1_8 78 15 s1_8_7_ok) (sl cp1_8 93 7 s1_8_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_8_ok
  have b1_9 : G2Span excludedSet cp1_9 chkPt2 :=
    spS cp1_9 chkPt2 (sT (sT (sT (sl cp1_9 0 11 s1_9_0_ok) (sl cp1_9 11 2 s1_9_1_ok) (by decide)) (sT (sl cp1_9 13 2 s1_9_2_ok) (sl cp1_9 15 1 s1_9_3_ok) (by decide)) (by decide)) (sT (sT (sl cp1_9 16 1 s1_9_4_ok) (sl cp1_9 17 1 s1_9_5_ok) (by decide)) (sT (sl cp1_9 18 1 s1_9_6_ok) (sT (sl cp1_9 19 1 s1_9_7_ok) (sl cp1_9 20 1 s1_9_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e1_9_ok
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
      b1_6 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_7 <|
    G2Span_trans (hm1 (by simp only [midPts1, List.mem_cons, true_or, or_true]))
      b1_8 b1_9
  have b2_0 : G2Span excludedSet chkPt2 cp2_1 :=
    spS chkPt2 cp2_1 (sT (sT (sl chkPt2 0 1 s2_0_0_ok) (sl chkPt2 1 1 s2_0_1_ok) (by decide)) (sT (sl chkPt2 2 1 s2_0_2_ok) (sl chkPt2 3 1 s2_0_3_ok) (by decide)) (by decide)) e2_0_ok
  have b2_1 : G2Span excludedSet cp2_1 cp2_2 :=
    spS cp2_1 cp2_2 (sl cp2_1 0 1 s2_1_0_ok) e2_1_ok
  have b2_2 : G2Span excludedSet cp2_2 cp2_3 :=
    spS cp2_2 cp2_3 (sl cp2_2 0 1 s2_2_0_ok) e2_2_ok
  have b2_3 : G2Span excludedSet cp2_3 cp2_4 :=
    spS cp2_3 cp2_4 (sT (sl cp2_3 0 1 s2_3_0_ok) (sT (sl cp2_3 1 1 s2_3_1_ok) (sl cp2_3 2 1 s2_3_2_ok) (by decide)) (by decide)) e2_3_ok
  have b2_4 : G2Span excludedSet cp2_4 cp2_5 :=
    spS cp2_4 cp2_5 (sl cp2_4 0 1 s2_4_0_ok) e2_4_ok
  have b2_5 : G2Span excludedSet cp2_5 cp2_6 :=
    spS cp2_5 cp2_6 (sT (sl cp2_5 0 1 s2_5_0_ok) (sT (sl cp2_5 1 3 s2_5_1_ok) (sl cp2_5 4 1 s2_5_2_ok) (by decide)) (by decide)) e2_5_ok
  have b2_6 : G2Span excludedSet cp2_6 cp2_7 :=
    spS cp2_6 cp2_7 (sT (sl cp2_6 0 1 s2_6_0_ok) (sT (sl cp2_6 1 1 s2_6_1_ok) (sl cp2_6 2 1 s2_6_2_ok) (by decide)) (by decide)) e2_6_ok
  have b2_7 : G2Span excludedSet cp2_7 cp2_8 :=
    spS cp2_7 cp2_8 (sl cp2_7 0 1 s2_7_0_ok) e2_7_ok
  have b2_8 : G2Span excludedSet cp2_8 cp2_9 :=
    spS cp2_8 cp2_9 (sl cp2_8 0 1 s2_8_0_ok) e2_8_ok
  have b2_9 : G2Span excludedSet cp2_9 cp2_10 :=
    spS cp2_9 cp2_10 (sT (sl cp2_9 0 1 s2_9_0_ok) (sl cp2_9 1 3 s2_9_1_ok) (by decide)) e2_9_ok
  have b2_10 : G2Span excludedSet cp2_10 cp2_11 :=
    spS cp2_10 cp2_11 (sT (sT (sl cp2_10 0 1 s2_10_0_ok) (sl cp2_10 1 1 s2_10_1_ok) (by decide)) (sT (sl cp2_10 2 1 s2_10_2_ok) (sT (sl cp2_10 3 1 s2_10_3_ok) (sl cp2_10 4 1 s2_10_4_ok) (by decide)) (by decide)) (by decide)) e2_10_ok
  have b2_11 : G2Span excludedSet cp2_11 cp2_12 :=
    spS cp2_11 cp2_12 (sT (sT (sT (sl cp2_11 0 1 s2_11_0_ok) (sT (sl cp2_11 1 1 s2_11_1_ok) (sl cp2_11 2 1 s2_11_2_ok) (by decide)) (by decide)) (sT (sl cp2_11 3 1 s2_11_3_ok) (sT (sl cp2_11 4 1 s2_11_4_ok) (sl cp2_11 5 1 s2_11_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp2_11 6 13 s2_11_6_ok) (sT (sl cp2_11 19 15 s2_11_7_ok) (sl cp2_11 34 15 s2_11_8_ok) (by decide)) (by decide)) (sT (sl cp2_11 49 15 s2_11_9_ok) (sT (sl cp2_11 64 5 s2_11_10_ok) (sl cp2_11 69 1 s2_11_11_ok) (by decide)) (by decide)) (by decide)) (by decide)) e2_11_ok
  have b2_12 : G2Span excludedSet cp2_12 cp2_13 :=
    spS cp2_12 cp2_13 (sT (sT (sl cp2_12 0 1 s2_12_0_ok) (sT (sl cp2_12 1 1 s2_12_1_ok) (sl cp2_12 2 15 s2_12_2_ok) (by decide)) (by decide)) (sT (sl cp2_12 17 4 s2_12_3_ok) (sT (sl cp2_12 21 1 s2_12_4_ok) (sl cp2_12 22 1 s2_12_5_ok) (by decide)) (by decide)) (by decide)) e2_12_ok
  have b2_13 : G2Span excludedSet cp2_13 cp2_14 :=
    spS cp2_13 cp2_14 (sT (sT (sT (sl cp2_13 0 1 s2_13_0_ok) (sl cp2_13 1 1 s2_13_1_ok) (by decide)) (sT (sl cp2_13 2 1 s2_13_2_ok) (sl cp2_13 3 1 s2_13_3_ok) (by decide)) (by decide)) (sT (sT (sl cp2_13 4 4 s2_13_4_ok) (sl cp2_13 8 1 s2_13_5_ok) (by decide)) (sT (sl cp2_13 9 1 s2_13_6_ok) (sl cp2_13 10 1 s2_13_7_ok) (by decide)) (by decide)) (by decide)) e2_13_ok
  have b2_14 : G2Span excludedSet cp2_14 cp2_15 :=
    spS cp2_14 cp2_15 (sT (sl cp2_14 0 1 s2_14_0_ok) (sT (sl cp2_14 1 1 s2_14_1_ok) (sl cp2_14 2 1 s2_14_2_ok) (by decide)) (by decide)) e2_14_ok
  have b2_15 : G2Span excludedSet cp2_15 cp2_16 :=
    spS cp2_15 cp2_16 (sT (sl cp2_15 0 1 s2_15_0_ok) (sl cp2_15 1 1 s2_15_1_ok) (by decide)) e2_15_ok
  have b2_16 : G2Span excludedSet cp2_16 cp2_17 :=
    spS cp2_16 cp2_17 (sT (sT (sl cp2_16 0 1 s2_16_0_ok) (sl cp2_16 1 1 s2_16_1_ok) (by decide)) (sT (sl cp2_16 2 1 s2_16_2_ok) (sT (sl cp2_16 3 1 s2_16_3_ok) (sl cp2_16 4 1 s2_16_4_ok) (by decide)) (by decide)) (by decide)) e2_16_ok
  have b2_17 : G2Span excludedSet cp2_17 cp2_18 :=
    spS cp2_17 cp2_18 (sT (sT (sl cp2_17 0 1 s2_17_0_ok) (sT (sl cp2_17 1 1 s2_17_1_ok) (sl cp2_17 2 1 s2_17_2_ok) (by decide)) (by decide)) (sT (sT (sl cp2_17 3 1 s2_17_3_ok) (sl cp2_17 4 1 s2_17_4_ok) (by decide)) (sT (sl cp2_17 5 1 s2_17_5_ok) (sl cp2_17 6 1 s2_17_6_ok) (by decide)) (by decide)) (by decide)) e2_17_ok
  have b2_18 : G2Span excludedSet cp2_18 cp2_19 :=
    spS cp2_18 cp2_19 (sT (sT (sT (sl cp2_18 0 1 s2_18_0_ok) (sl cp2_18 1 1 s2_18_1_ok) (by decide)) (sT (sl cp2_18 2 1 s2_18_2_ok) (sl cp2_18 3 1 s2_18_3_ok) (by decide)) (by decide)) (sT (sT (sl cp2_18 4 1 s2_18_4_ok) (sl cp2_18 5 1 s2_18_5_ok) (by decide)) (sT (sl cp2_18 6 1 s2_18_6_ok) (sT (sl cp2_18 7 1 s2_18_7_ok) (sl cp2_18 8 1 s2_18_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e2_18_ok
  have b2_19 : G2Span excludedSet cp2_19 cp2_20 :=
    spS cp2_19 cp2_20 (sT (sT (sl cp2_19 0 1 s2_19_0_ok) (sT (sl cp2_19 1 1 s2_19_1_ok) (sl cp2_19 2 1 s2_19_2_ok) (by decide)) (by decide)) (sT (sT (sl cp2_19 3 1 s2_19_3_ok) (sl cp2_19 4 1 s2_19_4_ok) (by decide)) (sT (sl cp2_19 5 6 s2_19_5_ok) (sl cp2_19 11 3 s2_19_6_ok) (by decide)) (by decide)) (by decide)) e2_19_ok
  have b2_20 : G2Span excludedSet cp2_20 chkPt3 :=
    spS cp2_20 chkPt3 (sT (sl cp2_20 0 1 s2_20_0_ok) (sT (sl cp2_20 1 1 s2_20_1_ok) (sl cp2_20 2 1 s2_20_2_ok) (by decide)) (by decide)) e2_20_ok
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
      b2_7 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_8 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_9 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_10 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_11 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_12 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_13 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_14 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_15 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_16 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_17 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_18 <|
    G2Span_trans (hm2 (by simp only [midPts2, List.mem_cons, true_or, or_true]))
      b2_19 b2_20
  have b3_0 : G2Span excludedSet chkPt3 cp3_1 :=
    spS chkPt3 cp3_1 (sT (sT (sT (sl chkPt3 0 4 s3_0_0_ok) (sT (sl chkPt3 4 5 s3_0_1_ok) (sl chkPt3 9 2 s3_0_2_ok) (by decide)) (by decide)) (sT (sl chkPt3 11 1 s3_0_3_ok) (sT (sl chkPt3 12 2 s3_0_4_ok) (sl chkPt3 14 1 s3_0_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl chkPt3 15 4 s3_0_6_ok) (sT (sl chkPt3 19 4 s3_0_7_ok) (sl chkPt3 23 3 s3_0_8_ok) (by decide)) (by decide)) (sT (sl chkPt3 26 3 s3_0_9_ok) (sT (sl chkPt3 29 1 s3_0_10_ok) (sl chkPt3 30 1 s3_0_11_ok) (by decide)) (by decide)) (by decide)) (by decide)) e3_0_ok
  have b3_1 : G2Span excludedSet cp3_1 cp3_2 :=
    spS cp3_1 cp3_2 (sT (sT (sl cp3_1 0 1 s3_1_0_ok) (sl cp3_1 1 1 s3_1_1_ok) (by decide)) (sT (sl cp3_1 2 1 s3_1_2_ok) (sl cp3_1 3 1 s3_1_3_ok) (by decide)) (by decide)) e3_1_ok
  have b3_2 : G2Span excludedSet cp3_2 cp3_3 :=
    spS cp3_2 cp3_3 (sT (sl cp3_2 0 1 s3_2_0_ok) (sl cp3_2 1 1 s3_2_1_ok) (by decide)) e3_2_ok
  have b3_3 : G2Span excludedSet cp3_3 cp3_4 :=
    spS cp3_3 cp3_4 (sT (sl cp3_3 0 1 s3_3_0_ok) (sl cp3_3 1 1 s3_3_1_ok) (by decide)) e3_3_ok
  have b3_4 : G2Span excludedSet cp3_4 cp3_5 :=
    spS cp3_4 cp3_5 (sT (sl cp3_4 0 1 s3_4_0_ok) (sl cp3_4 1 1 s3_4_1_ok) (by decide)) e3_4_ok
  have b3_5 : G2Span excludedSet cp3_5 cp3_6 :=
    spS cp3_5 cp3_6 (sT (sl cp3_5 0 1 s3_5_0_ok) (sl cp3_5 1 1 s3_5_1_ok) (by decide)) e3_5_ok
  have b3_6 : G2Span excludedSet cp3_6 cp3_7 :=
    spS cp3_6 cp3_7 (sT (sl cp3_6 0 1 s3_6_0_ok) (sl cp3_6 1 1 s3_6_1_ok) (by decide)) e3_6_ok
  have b3_7 : G2Span excludedSet cp3_7 cp3_8 :=
    spS cp3_7 cp3_8 (sT (sl cp3_7 0 1 s3_7_0_ok) (sl cp3_7 1 1 s3_7_1_ok) (by decide)) e3_7_ok
  have b3_8 : G2Span excludedSet cp3_8 cp3_9 :=
    spS cp3_8 cp3_9 (sT (sl cp3_8 0 1 s3_8_0_ok) (sl cp3_8 1 1 s3_8_1_ok) (by decide)) e3_8_ok
  have b3_9 : G2Span excludedSet cp3_9 cp3_10 :=
    spS cp3_9 cp3_10 (sT (sT (sT (sl cp3_9 0 1 s3_9_0_ok) (sl cp3_9 1 2 s3_9_1_ok) (by decide)) (sT (sl cp3_9 3 1 s3_9_2_ok) (sl cp3_9 4 15 s3_9_3_ok) (by decide)) (by decide)) (sT (sT (sl cp3_9 19 15 s3_9_4_ok) (sl cp3_9 34 15 s3_9_5_ok) (by decide)) (sT (sl cp3_9 49 15 s3_9_6_ok) (sl cp3_9 64 2 s3_9_7_ok) (by decide)) (by decide)) (by decide)) e3_9_ok
  have b3_10 : G2Span excludedSet cp3_10 cp3_11 :=
    spS cp3_10 cp3_11 (sT (sT (sT (sl cp3_10 0 6 s3_10_0_ok) (sT (sl cp3_10 6 1 s3_10_1_ok) (sl cp3_10 7 1 s3_10_2_ok) (by decide)) (by decide)) (sT (sl cp3_10 8 1 s3_10_3_ok) (sT (sl cp3_10 9 1 s3_10_4_ok) (sl cp3_10 10 4 s3_10_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp3_10 14 15 s3_10_6_ok) (sT (sl cp3_10 29 15 s3_10_7_ok) (sl cp3_10 44 15 s3_10_8_ok) (by decide)) (by decide)) (sT (sl cp3_10 59 15 s3_10_9_ok) (sT (sl cp3_10 74 15 s3_10_10_ok) (sl cp3_10 89 11 s3_10_11_ok) (by decide)) (by decide)) (by decide)) (by decide)) e3_10_ok
  have b3_11 : G2Span excludedSet cp3_11 cp3_12 :=
    spS cp3_11 cp3_12 (sT (sT (sl cp3_11 0 15 s3_11_0_ok) (sT (sl cp3_11 15 15 s3_11_1_ok) (sl cp3_11 30 15 s3_11_2_ok) (by decide)) (by decide)) (sT (sT (sl cp3_11 45 15 s3_11_3_ok) (sl cp3_11 60 15 s3_11_4_ok) (by decide)) (sT (sl cp3_11 75 15 s3_11_5_ok) (sl cp3_11 90 10 s3_11_6_ok) (by decide)) (by decide)) (by decide)) e3_11_ok
  have b3_12 : G2Span excludedSet cp3_12 cp3_13 :=
    spS cp3_12 cp3_13 (sT (sT (sT (sl cp3_12 0 5 s3_12_0_ok) (sl cp3_12 5 5 s3_12_1_ok) (by decide)) (sT (sl cp3_12 10 10 s3_12_2_ok) (sl cp3_12 20 15 s3_12_3_ok) (by decide)) (by decide)) (sT (sT (sl cp3_12 35 15 s3_12_4_ok) (sl cp3_12 50 15 s3_12_5_ok) (by decide)) (sT (sl cp3_12 65 15 s3_12_6_ok) (sT (sl cp3_12 80 15 s3_12_7_ok) (sl cp3_12 95 5 s3_12_8_ok) (by decide)) (by decide)) (by decide)) (by decide)) e3_12_ok
  have b3_13 : G2Span excludedSet cp3_13 chkPt4 :=
    spS cp3_13 chkPt4 (sT (sT (sl cp3_13 0 15 s3_13_0_ok) (sT (sl cp3_13 15 15 s3_13_1_ok) (sl cp3_13 30 15 s3_13_2_ok) (by decide)) (by decide)) (sT (sl cp3_13 45 15 s3_13_3_ok) (sT (sl cp3_13 60 15 s3_13_4_ok) (sl cp3_13 75 11 s3_13_5_ok) (by decide)) (by decide)) (by decide)) e3_13_ok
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
      b3_11 <|
    G2Span_trans (hm3 (by simp only [midPts3, List.mem_cons, true_or, or_true]))
      b3_12 b3_13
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
    spS cp4_8 cp4_9 (sT (sT (sT (sT (sl cp4_8 0 15 s4_8_0_ok) (sl cp4_8 15 15 s4_8_1_ok) (by decide)) (sT (sl cp4_8 30 14 s4_8_2_ok) (sl cp4_8 44 8 s4_8_3_ok) (by decide)) (by decide)) (sT (sT (sl cp4_8 52 5 s4_8_4_ok) (sl cp4_8 57 3 s4_8_5_ok) (by decide)) (sT (sl cp4_8 60 3 s4_8_6_ok) (sl cp4_8 63 3 s4_8_7_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_8 66 2 s4_8_8_ok) (sl cp4_8 68 2 s4_8_9_ok) (by decide)) (sT (sl cp4_8 70 2 s4_8_10_ok) (sl cp4_8 72 2 s4_8_11_ok) (by decide)) (by decide)) (sT (sT (sl cp4_8 74 2 s4_8_12_ok) (sl cp4_8 76 1 s4_8_13_ok) (by decide)) (sT (sl cp4_8 77 1 s4_8_14_ok) (sT (sl cp4_8 78 1 s4_8_15_ok) (sl cp4_8 79 1 s4_8_16_ok) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) e4_8_ok
  have b4_9 : G2Span excludedSet cp4_9 cp4_10 :=
    spS cp4_9 cp4_10 (sT (sT (sT (sT (sl cp4_9 0 1 s4_9_0_ok) (sT (sl cp4_9 1 1 s4_9_1_ok) (sl cp4_9 2 1 s4_9_2_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 3 1 s4_9_3_ok) (sl cp4_9 4 1 s4_9_4_ok) (by decide)) (sT (sl cp4_9 5 1 s4_9_5_ok) (sl cp4_9 6 1 s4_9_6_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_9 7 1 s4_9_7_ok) (sl cp4_9 8 1 s4_9_8_ok) (by decide)) (sT (sl cp4_9 9 1 s4_9_9_ok) (sl cp4_9 10 1 s4_9_10_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 11 1 s4_9_11_ok) (sl cp4_9 12 1 s4_9_12_ok) (by decide)) (sT (sl cp4_9 13 1 s4_9_13_ok) (sl cp4_9 14 1 s4_9_14_ok) (by decide)) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sT (sl cp4_9 15 1 s4_9_15_ok) (sl cp4_9 16 1 s4_9_16_ok) (by decide)) (sT (sl cp4_9 17 1 s4_9_17_ok) (sl cp4_9 18 1 s4_9_18_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 19 1 s4_9_19_ok) (sl cp4_9 20 1 s4_9_20_ok) (by decide)) (sT (sl cp4_9 21 1 s4_9_21_ok) (sl cp4_9 22 1 s4_9_22_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sT (sl cp4_9 23 1 s4_9_23_ok) (sl cp4_9 24 1 s4_9_24_ok) (by decide)) (sT (sl cp4_9 25 1 s4_9_25_ok) (sl cp4_9 26 1 s4_9_26_ok) (by decide)) (by decide)) (sT (sT (sl cp4_9 27 1 s4_9_27_ok) (sl cp4_9 28 1 s4_9_28_ok) (by decide)) (sT (sl cp4_9 29 1 s4_9_29_ok) (sl cp4_9 30 1 s4_9_30_ok) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) e4_9_ok
  have b4_10 : G2Span excludedSet cp4_10 cp4_last :=
    spS cp4_10 cp4_last (sT (sT (sT (sl cp4_10 0 1 s4_10_0_ok) (sT (sl cp4_10 1 1 s4_10_1_ok) (sl cp4_10 2 1 s4_10_2_ok) (by decide)) (by decide)) (sT (sl cp4_10 3 1 s4_10_3_ok) (sT (sl cp4_10 4 1 s4_10_4_ok) (sl cp4_10 5 1 s4_10_5_ok) (by decide)) (by decide)) (by decide)) (sT (sT (sl cp4_10 6 1 s4_10_6_ok) (sT (sl cp4_10 7 1 s4_10_7_ok) (sl cp4_10 8 1 s4_10_8_ok) (by decide)) (by decide)) (sT (sT (sl cp4_10 9 1 s4_10_9_ok) (sl cp4_10 10 1 s4_10_10_ok) (by decide)) (sT (sl cp4_10 11 1 s4_10_11_ok) (sl cp4_10 12 1 s4_10_12_ok) (by decide)) (by decide)) (by decide)) (by decide)) e4_10_ok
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
      b4_10 b4_last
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
      (1570394940000 : ℝ) /
        1000000000000 := by
  unfold Rn Rd; norm_num

theorem c94_additive_exact :
    c94.AdditiveBound
      ((1570394940000 : ℝ) /
        1000000000000) 8779 := by
  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.1
  rwa [Rn_Rd_eq] at h

theorem c94_le_exact_proof :
    C94 ≤ (((1570394940000 : ℝ) /
      1000000000000 : ℝ) : EReal) := by
  have h := (c94_master excludedSet ((Rn : ℝ) / Rd) hG2_all).2.2
  rw [Rn_Rd_eq] at h
  exact le_trans (iInf₂_le c94 c94_feasible) h

theorem c94_le_1570394940000_proof :
    C94 ≤ (((1570394940000 : ℝ) / 1000000000000 : ℝ) : EReal) := by
  refine le_trans c94_le_exact_proof ?_
  exact EReal.coe_le_coe_iff.mpr (by norm_num)

end C94.Cert
