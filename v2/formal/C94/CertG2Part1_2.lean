-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_5_0_ok : checkG2Slice cp1_5 0 1 = true := by decide +kernel
theorem s1_5_1_ok : checkG2Slice cp1_5 1 1 = true := by decide +kernel
theorem s1_5_2_ok : checkG2Slice cp1_5 2 1 = true := by decide +kernel
theorem s1_5_3_ok : checkG2Slice cp1_5 3 6 = true := by decide +kernel
theorem s1_5_4_ok : checkG2Slice cp1_5 9 6 = true := by decide +kernel
theorem s1_5_5_ok : checkG2Slice cp1_5 15 3 = true := by decide +kernel
theorem s1_5_6_ok : checkG2Slice cp1_5 18 2 = true := by decide +kernel
theorem s1_5_7_ok : checkG2Slice cp1_5 20 2 = true := by decide +kernel
theorem s1_5_8_ok : checkG2Slice cp1_5 22 1 = true := by decide +kernel
theorem e1_5_ok : checkG2EndPt cp1_5 cp1_6 = true := by decide +kernel

theorem s1_6_0_ok : checkG2Slice cp1_6 0 15 = true := by decide +kernel
theorem s1_6_1_ok : checkG2Slice cp1_6 15 15 = true := by decide +kernel
theorem s1_6_2_ok : checkG2Slice cp1_6 30 4 = true := by decide +kernel
theorem s1_6_3_ok : checkG2Slice cp1_6 34 3 = true := by decide +kernel
theorem s1_6_4_ok : checkG2Slice cp1_6 37 9 = true := by decide +kernel
theorem s1_6_5_ok : checkG2Slice cp1_6 46 11 = true := by decide +kernel
theorem s1_6_6_ok : checkG2Slice cp1_6 57 3 = true := by decide +kernel
theorem s1_6_7_ok : checkG2Slice cp1_6 60 1 = true := by decide +kernel
theorem s1_6_8_ok : checkG2Slice cp1_6 61 1 = true := by decide +kernel
theorem s1_6_9_ok : checkG2Slice cp1_6 62 1 = true := by decide +kernel
theorem s1_6_10_ok : checkG2Slice cp1_6 63 1 = true := by decide +kernel
theorem s1_6_11_ok : checkG2Slice cp1_6 64 1 = true := by decide +kernel
theorem s1_6_12_ok : checkG2Slice cp1_6 65 1 = true := by decide +kernel
theorem e1_6_ok : checkG2EndPt cp1_6 cp1_7 = true := by decide +kernel


end C94.Cert
