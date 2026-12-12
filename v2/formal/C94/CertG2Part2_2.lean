-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_8_0_ok : checkG2Slice cp2_8 0 1 = true := by decide +kernel
theorem e2_8_ok : checkG2EndPt cp2_8 cp2_9 = true := by decide +kernel

theorem s2_9_0_ok : checkG2Slice cp2_9 0 1 = true := by decide +kernel
theorem s2_9_1_ok : checkG2Slice cp2_9 1 3 = true := by decide +kernel
theorem e2_9_ok : checkG2EndPt cp2_9 cp2_10 = true := by decide +kernel

theorem s2_10_0_ok : checkG2Slice cp2_10 0 1 = true := by decide +kernel
theorem s2_10_1_ok : checkG2Slice cp2_10 1 1 = true := by decide +kernel
theorem s2_10_2_ok : checkG2Slice cp2_10 2 1 = true := by decide +kernel
theorem s2_10_3_ok : checkG2Slice cp2_10 3 1 = true := by decide +kernel
theorem s2_10_4_ok : checkG2Slice cp2_10 4 1 = true := by decide +kernel
theorem e2_10_ok : checkG2EndPt cp2_10 cp2_11 = true := by decide +kernel


end C94.Cert
