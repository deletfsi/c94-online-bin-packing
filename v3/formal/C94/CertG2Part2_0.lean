-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_0_0_ok : checkG2Slice chkPt2 0 15 = true := by decide +kernel
theorem s2_0_1_ok : checkG2Slice chkPt2 15 13 = true := by decide +kernel
theorem s2_0_2_ok : checkG2Slice chkPt2 28 2 = true := by decide +kernel
theorem s2_0_3_ok : checkG2Slice chkPt2 30 2 = true := by decide +kernel
theorem s2_0_4_ok : checkG2Slice chkPt2 32 1 = true := by decide +kernel
theorem s2_0_5_ok : checkG2Slice chkPt2 33 1 = true := by decide +kernel
theorem s2_0_6_ok : checkG2Slice chkPt2 34 10 = true := by decide +kernel
theorem s2_0_7_ok : checkG2Slice chkPt2 44 15 = true := by decide +kernel
theorem s2_0_8_ok : checkG2Slice chkPt2 59 15 = true := by decide +kernel
theorem s2_0_9_ok : checkG2Slice chkPt2 74 15 = true := by decide +kernel
theorem s2_0_10_ok : checkG2Slice chkPt2 89 11 = true := by decide +kernel
theorem e2_0_ok : checkG2EndPt chkPt2 cp2_1 = true := by decide +kernel

theorem s2_1_0_ok : checkG2Slice cp2_1 0 15 = true := by decide +kernel
theorem s2_1_1_ok : checkG2Slice cp2_1 15 4 = true := by decide +kernel
theorem s2_1_2_ok : checkG2Slice cp2_1 19 1 = true := by decide +kernel
theorem s2_1_3_ok : checkG2Slice cp2_1 20 1 = true := by decide +kernel
theorem s2_1_4_ok : checkG2Slice cp2_1 21 1 = true := by decide +kernel
theorem s2_1_5_ok : checkG2Slice cp2_1 22 1 = true := by decide +kernel
theorem s2_1_6_ok : checkG2Slice cp2_1 23 1 = true := by decide +kernel
theorem s2_1_7_ok : checkG2Slice cp2_1 24 1 = true := by decide +kernel
theorem s2_1_8_ok : checkG2Slice cp2_1 25 1 = true := by decide +kernel
theorem s2_1_9_ok : checkG2Slice cp2_1 26 2 = true := by decide +kernel
theorem e2_1_ok : checkG2EndPt cp2_1 cp2_2 = true := by decide +kernel


end C94.Cert
