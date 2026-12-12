-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_7_0_ok : checkG2Slice cp1_7 0 1 = true := by decide +kernel
theorem s1_7_1_ok : checkG2Slice cp1_7 1 1 = true := by decide +kernel
theorem s1_7_2_ok : checkG2Slice cp1_7 2 15 = true := by decide +kernel
theorem s1_7_3_ok : checkG2Slice cp1_7 17 15 = true := by decide +kernel
theorem s1_7_4_ok : checkG2Slice cp1_7 32 15 = true := by decide +kernel
theorem s1_7_5_ok : checkG2Slice cp1_7 47 7 = true := by decide +kernel
theorem s1_7_6_ok : checkG2Slice cp1_7 54 1 = true := by decide +kernel
theorem s1_7_7_ok : checkG2Slice cp1_7 55 1 = true := by decide +kernel
theorem s1_7_8_ok : checkG2Slice cp1_7 56 1 = true := by decide +kernel
theorem s1_7_9_ok : checkG2Slice cp1_7 57 1 = true := by decide +kernel
theorem s1_7_10_ok : checkG2Slice cp1_7 58 1 = true := by decide +kernel
theorem s1_7_11_ok : checkG2Slice cp1_7 59 1 = true := by decide +kernel
theorem s1_7_12_ok : checkG2Slice cp1_7 60 1 = true := by decide +kernel
theorem s1_7_13_ok : checkG2Slice cp1_7 61 2 = true := by decide +kernel
theorem s1_7_14_ok : checkG2Slice cp1_7 63 2 = true := by decide +kernel
theorem e1_7_ok : checkG2EndPt cp1_7 cp1_8 = true := by decide +kernel

theorem s1_8_0_ok : checkG2Slice cp1_8 0 6 = true := by decide +kernel
theorem s1_8_1_ok : checkG2Slice cp1_8 6 15 = true := by decide +kernel
theorem s1_8_2_ok : checkG2Slice cp1_8 21 13 = true := by decide +kernel
theorem s1_8_3_ok : checkG2Slice cp1_8 34 8 = true := by decide +kernel
theorem s1_8_4_ok : checkG2Slice cp1_8 42 15 = true := by decide +kernel
theorem s1_8_5_ok : checkG2Slice cp1_8 57 6 = true := by decide +kernel
theorem s1_8_6_ok : checkG2Slice cp1_8 63 15 = true := by decide +kernel
theorem s1_8_7_ok : checkG2Slice cp1_8 78 15 = true := by decide +kernel
theorem s1_8_8_ok : checkG2Slice cp1_8 93 7 = true := by decide +kernel
theorem e1_8_ok : checkG2EndPt cp1_8 cp1_9 = true := by decide +kernel


end C94.Cert
