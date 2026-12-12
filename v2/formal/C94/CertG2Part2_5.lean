-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_16_0_ok : checkG2Slice cp2_16 0 1 = true := by decide +kernel
theorem s2_16_1_ok : checkG2Slice cp2_16 1 1 = true := by decide +kernel
theorem s2_16_2_ok : checkG2Slice cp2_16 2 1 = true := by decide +kernel
theorem s2_16_3_ok : checkG2Slice cp2_16 3 1 = true := by decide +kernel
theorem s2_16_4_ok : checkG2Slice cp2_16 4 1 = true := by decide +kernel
theorem e2_16_ok : checkG2EndPt cp2_16 cp2_17 = true := by decide +kernel

theorem s2_17_0_ok : checkG2Slice cp2_17 0 1 = true := by decide +kernel
theorem s2_17_1_ok : checkG2Slice cp2_17 1 1 = true := by decide +kernel
theorem s2_17_2_ok : checkG2Slice cp2_17 2 1 = true := by decide +kernel
theorem s2_17_3_ok : checkG2Slice cp2_17 3 1 = true := by decide +kernel
theorem s2_17_4_ok : checkG2Slice cp2_17 4 1 = true := by decide +kernel
theorem s2_17_5_ok : checkG2Slice cp2_17 5 1 = true := by decide +kernel
theorem s2_17_6_ok : checkG2Slice cp2_17 6 1 = true := by decide +kernel
theorem e2_17_ok : checkG2EndPt cp2_17 cp2_18 = true := by decide +kernel

theorem s2_18_0_ok : checkG2Slice cp2_18 0 1 = true := by decide +kernel
theorem s2_18_1_ok : checkG2Slice cp2_18 1 1 = true := by decide +kernel
theorem s2_18_2_ok : checkG2Slice cp2_18 2 1 = true := by decide +kernel
theorem s2_18_3_ok : checkG2Slice cp2_18 3 1 = true := by decide +kernel
theorem s2_18_4_ok : checkG2Slice cp2_18 4 1 = true := by decide +kernel
theorem s2_18_5_ok : checkG2Slice cp2_18 5 1 = true := by decide +kernel
theorem s2_18_6_ok : checkG2Slice cp2_18 6 1 = true := by decide +kernel
theorem s2_18_7_ok : checkG2Slice cp2_18 7 1 = true := by decide +kernel
theorem s2_18_8_ok : checkG2Slice cp2_18 8 1 = true := by decide +kernel
theorem e2_18_ok : checkG2EndPt cp2_18 cp2_19 = true := by decide +kernel


end C94.Cert
