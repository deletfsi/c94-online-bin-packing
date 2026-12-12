-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_6_0_ok : checkG2Slice cp2_6 0 1 = true := by decide +kernel
theorem s2_6_1_ok : checkG2Slice cp2_6 1 1 = true := by decide +kernel
theorem s2_6_2_ok : checkG2Slice cp2_6 2 1 = true := by decide +kernel
theorem s2_6_3_ok : checkG2Slice cp2_6 3 1 = true := by decide +kernel
theorem s2_6_4_ok : checkG2Slice cp2_6 4 1 = true := by decide +kernel
theorem s2_6_5_ok : checkG2Slice cp2_6 5 1 = true := by decide +kernel
theorem s2_6_6_ok : checkG2Slice cp2_6 6 1 = true := by decide +kernel
theorem e2_6_ok : checkG2EndPt cp2_6 cp2_7 = true := by decide +kernel

theorem s2_7_0_ok : checkG2Slice cp2_7 0 1 = true := by decide +kernel
theorem s2_7_1_ok : checkG2Slice cp2_7 1 1 = true := by decide +kernel
theorem s2_7_2_ok : checkG2Slice cp2_7 2 1 = true := by decide +kernel
theorem s2_7_3_ok : checkG2Slice cp2_7 3 1 = true := by decide +kernel
theorem s2_7_4_ok : checkG2Slice cp2_7 4 1 = true := by decide +kernel
theorem s2_7_5_ok : checkG2Slice cp2_7 5 1 = true := by decide +kernel
theorem s2_7_6_ok : checkG2Slice cp2_7 6 1 = true := by decide +kernel
theorem s2_7_7_ok : checkG2Slice cp2_7 7 1 = true := by decide +kernel
theorem s2_7_8_ok : checkG2Slice cp2_7 8 1 = true := by decide +kernel
theorem e2_7_ok : checkG2EndPt cp2_7 cp2_8 = true := by decide +kernel


end C94.Cert
