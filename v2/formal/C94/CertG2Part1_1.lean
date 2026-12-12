-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_3_0_ok : checkG2Slice cp1_3 0 15 = true := by decide +kernel
theorem s1_3_1_ok : checkG2Slice cp1_3 15 15 = true := by decide +kernel
theorem s1_3_2_ok : checkG2Slice cp1_3 30 15 = true := by decide +kernel
theorem s1_3_3_ok : checkG2Slice cp1_3 45 15 = true := by decide +kernel
theorem s1_3_4_ok : checkG2Slice cp1_3 60 15 = true := by decide +kernel
theorem s1_3_5_ok : checkG2Slice cp1_3 75 15 = true := by decide +kernel
theorem s1_3_6_ok : checkG2Slice cp1_3 90 10 = true := by decide +kernel
theorem e1_3_ok : checkG2EndPt cp1_3 cp1_4 = true := by decide +kernel

theorem s1_4_0_ok : checkG2Slice cp1_4 0 15 = true := by decide +kernel
theorem s1_4_1_ok : checkG2Slice cp1_4 15 15 = true := by decide +kernel
theorem s1_4_2_ok : checkG2Slice cp1_4 30 3 = true := by decide +kernel
theorem s1_4_3_ok : checkG2Slice cp1_4 33 2 = true := by decide +kernel
theorem s1_4_4_ok : checkG2Slice cp1_4 35 1 = true := by decide +kernel
theorem s1_4_5_ok : checkG2Slice cp1_4 36 1 = true := by decide +kernel
theorem s1_4_6_ok : checkG2Slice cp1_4 37 1 = true := by decide +kernel
theorem s1_4_7_ok : checkG2Slice cp1_4 38 1 = true := by decide +kernel
theorem s1_4_8_ok : checkG2Slice cp1_4 39 1 = true := by decide +kernel
theorem s1_4_9_ok : checkG2Slice cp1_4 40 1 = true := by decide +kernel
theorem s1_4_10_ok : checkG2Slice cp1_4 41 1 = true := by decide +kernel
theorem s1_4_11_ok : checkG2Slice cp1_4 42 1 = true := by decide +kernel
theorem e1_4_ok : checkG2EndPt cp1_4 cp1_5 = true := by decide +kernel


end C94.Cert
