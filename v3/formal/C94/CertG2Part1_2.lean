-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_4_0_ok : checkG2Slice cp1_4 0 15 = true := by decide +kernel
theorem s1_4_1_ok : checkG2Slice cp1_4 15 15 = true := by decide +kernel
theorem s1_4_2_ok : checkG2Slice cp1_4 30 4 = true := by decide +kernel
theorem s1_4_3_ok : checkG2Slice cp1_4 34 2 = true := by decide +kernel
theorem s1_4_4_ok : checkG2Slice cp1_4 36 1 = true := by decide +kernel
theorem s1_4_5_ok : checkG2Slice cp1_4 37 1 = true := by decide +kernel
theorem s1_4_6_ok : checkG2Slice cp1_4 38 1 = true := by decide +kernel
theorem s1_4_7_ok : checkG2Slice cp1_4 39 1 = true := by decide +kernel
theorem s1_4_8_ok : checkG2Slice cp1_4 40 1 = true := by decide +kernel
theorem s1_4_9_ok : checkG2Slice cp1_4 41 1 = true := by decide +kernel
theorem s1_4_10_ok : checkG2Slice cp1_4 42 1 = true := by decide +kernel
theorem s1_4_11_ok : checkG2Slice cp1_4 43 1 = true := by decide +kernel
theorem s1_4_12_ok : checkG2Slice cp1_4 44 1 = true := by decide +kernel
theorem e1_4_ok : checkG2EndPt cp1_4 cp1_5 = true := by decide +kernel

theorem s1_5_0_ok : checkG2Slice cp1_5 0 1 = true := by decide +kernel
theorem s1_5_1_ok : checkG2Slice cp1_5 1 1 = true := by decide +kernel
theorem s1_5_2_ok : checkG2Slice cp1_5 2 1 = true := by decide +kernel
theorem s1_5_3_ok : checkG2Slice cp1_5 3 1 = true := by decide +kernel
theorem s1_5_4_ok : checkG2Slice cp1_5 4 7 = true := by decide +kernel
theorem s1_5_5_ok : checkG2Slice cp1_5 11 5 = true := by decide +kernel
theorem s1_5_6_ok : checkG2Slice cp1_5 16 3 = true := by decide +kernel
theorem s1_5_7_ok : checkG2Slice cp1_5 19 15 = true := by decide +kernel
theorem s1_5_8_ok : checkG2Slice cp1_5 34 13 = true := by decide +kernel
theorem e1_5_ok : checkG2EndPt cp1_5 cp1_6 = true := by decide +kernel


end C94.Cert
