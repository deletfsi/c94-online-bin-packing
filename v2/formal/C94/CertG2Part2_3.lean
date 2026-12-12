-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_11_0_ok : checkG2Slice cp2_11 0 1 = true := by decide +kernel
theorem s2_11_1_ok : checkG2Slice cp2_11 1 1 = true := by decide +kernel
theorem s2_11_2_ok : checkG2Slice cp2_11 2 1 = true := by decide +kernel
theorem s2_11_3_ok : checkG2Slice cp2_11 3 1 = true := by decide +kernel
theorem s2_11_4_ok : checkG2Slice cp2_11 4 1 = true := by decide +kernel
theorem s2_11_5_ok : checkG2Slice cp2_11 5 1 = true := by decide +kernel
theorem s2_11_6_ok : checkG2Slice cp2_11 6 13 = true := by decide +kernel
theorem s2_11_7_ok : checkG2Slice cp2_11 19 15 = true := by decide +kernel
theorem s2_11_8_ok : checkG2Slice cp2_11 34 15 = true := by decide +kernel
theorem s2_11_9_ok : checkG2Slice cp2_11 49 15 = true := by decide +kernel
theorem s2_11_10_ok : checkG2Slice cp2_11 64 5 = true := by decide +kernel
theorem s2_11_11_ok : checkG2Slice cp2_11 69 1 = true := by decide +kernel
theorem e2_11_ok : checkG2EndPt cp2_11 cp2_12 = true := by decide +kernel

theorem s2_12_0_ok : checkG2Slice cp2_12 0 1 = true := by decide +kernel
theorem s2_12_1_ok : checkG2Slice cp2_12 1 1 = true := by decide +kernel
theorem s2_12_2_ok : checkG2Slice cp2_12 2 15 = true := by decide +kernel
theorem s2_12_3_ok : checkG2Slice cp2_12 17 4 = true := by decide +kernel
theorem s2_12_4_ok : checkG2Slice cp2_12 21 1 = true := by decide +kernel
theorem s2_12_5_ok : checkG2Slice cp2_12 22 1 = true := by decide +kernel
theorem e2_12_ok : checkG2EndPt cp2_12 cp2_13 = true := by decide +kernel


end C94.Cert
