-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_13_0_ok : checkG2Slice cp2_13 0 1 = true := by decide +kernel
theorem s2_13_1_ok : checkG2Slice cp2_13 1 1 = true := by decide +kernel
theorem s2_13_2_ok : checkG2Slice cp2_13 2 1 = true := by decide +kernel
theorem s2_13_3_ok : checkG2Slice cp2_13 3 1 = true := by decide +kernel
theorem s2_13_4_ok : checkG2Slice cp2_13 4 4 = true := by decide +kernel
theorem s2_13_5_ok : checkG2Slice cp2_13 8 1 = true := by decide +kernel
theorem s2_13_6_ok : checkG2Slice cp2_13 9 1 = true := by decide +kernel
theorem s2_13_7_ok : checkG2Slice cp2_13 10 1 = true := by decide +kernel
theorem e2_13_ok : checkG2EndPt cp2_13 cp2_14 = true := by decide +kernel

theorem s2_14_0_ok : checkG2Slice cp2_14 0 1 = true := by decide +kernel
theorem s2_14_1_ok : checkG2Slice cp2_14 1 1 = true := by decide +kernel
theorem s2_14_2_ok : checkG2Slice cp2_14 2 1 = true := by decide +kernel
theorem e2_14_ok : checkG2EndPt cp2_14 cp2_15 = true := by decide +kernel

theorem s2_15_0_ok : checkG2Slice cp2_15 0 1 = true := by decide +kernel
theorem s2_15_1_ok : checkG2Slice cp2_15 1 1 = true := by decide +kernel
theorem e2_15_ok : checkG2EndPt cp2_15 cp2_16 = true := by decide +kernel


end C94.Cert
