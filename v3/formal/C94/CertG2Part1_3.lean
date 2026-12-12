-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_6_0_ok : checkG2Slice cp1_6 0 5 = true := by decide +kernel
theorem s1_6_1_ok : checkG2Slice cp1_6 5 2 = true := by decide +kernel
theorem s1_6_2_ok : checkG2Slice cp1_6 7 1 = true := by decide +kernel
theorem s1_6_3_ok : checkG2Slice cp1_6 8 1 = true := by decide +kernel
theorem s1_6_4_ok : checkG2Slice cp1_6 9 1 = true := by decide +kernel
theorem s1_6_5_ok : checkG2Slice cp1_6 10 1 = true := by decide +kernel
theorem s1_6_6_ok : checkG2Slice cp1_6 11 1 = true := by decide +kernel
theorem s1_6_7_ok : checkG2Slice cp1_6 12 15 = true := by decide +kernel
theorem s1_6_8_ok : checkG2Slice cp1_6 27 5 = true := by decide +kernel
theorem s1_6_9_ok : checkG2Slice cp1_6 32 2 = true := by decide +kernel
theorem s1_6_10_ok : checkG2Slice cp1_6 34 1 = true := by decide +kernel
theorem s1_6_11_ok : checkG2Slice cp1_6 35 1 = true := by decide +kernel
theorem s1_6_12_ok : checkG2Slice cp1_6 36 1 = true := by decide +kernel
theorem s1_6_13_ok : checkG2Slice cp1_6 37 1 = true := by decide +kernel
theorem e1_6_ok : checkG2EndPt cp1_6 cp1_7 = true := by decide +kernel

theorem s1_7_0_ok : checkG2Slice cp1_7 0 1 = true := by decide +kernel
theorem s1_7_1_ok : checkG2Slice cp1_7 1 1 = true := by decide +kernel
theorem s1_7_2_ok : checkG2Slice cp1_7 2 1 = true := by decide +kernel
theorem s1_7_3_ok : checkG2Slice cp1_7 3 3 = true := by decide +kernel
theorem s1_7_4_ok : checkG2Slice cp1_7 6 15 = true := by decide +kernel
theorem s1_7_5_ok : checkG2Slice cp1_7 21 15 = true := by decide +kernel
theorem s1_7_6_ok : checkG2Slice cp1_7 36 1 = true := by decide +kernel
theorem s1_7_7_ok : checkG2Slice cp1_7 37 1 = true := by decide +kernel
theorem s1_7_8_ok : checkG2Slice cp1_7 38 1 = true := by decide +kernel
theorem s1_7_9_ok : checkG2Slice cp1_7 39 1 = true := by decide +kernel
theorem s1_7_10_ok : checkG2Slice cp1_7 40 14 = true := by decide +kernel
theorem s1_7_11_ok : checkG2Slice cp1_7 54 9 = true := by decide +kernel
theorem s1_7_12_ok : checkG2Slice cp1_7 63 3 = true := by decide +kernel
theorem s1_7_13_ok : checkG2Slice cp1_7 66 4 = true := by decide +kernel
theorem s1_7_14_ok : checkG2Slice cp1_7 70 15 = true := by decide +kernel
theorem s1_7_15_ok : checkG2Slice cp1_7 85 11 = true := by decide +kernel
theorem e1_7_ok : checkG2EndPt cp1_7 cp1_8 = true := by decide +kernel


end C94.Cert
