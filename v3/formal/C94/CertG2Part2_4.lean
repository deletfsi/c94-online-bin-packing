-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_8_0_ok : checkG2Slice cp2_8 0 1 = true := by decide +kernel
theorem s2_8_1_ok : checkG2Slice cp2_8 1 1 = true := by decide +kernel
theorem s2_8_2_ok : checkG2Slice cp2_8 2 1 = true := by decide +kernel
theorem s2_8_3_ok : checkG2Slice cp2_8 3 1 = true := by decide +kernel
theorem s2_8_4_ok : checkG2Slice cp2_8 4 6 = true := by decide +kernel
theorem s2_8_5_ok : checkG2Slice cp2_8 10 2 = true := by decide +kernel
theorem s2_8_6_ok : checkG2Slice cp2_8 12 1 = true := by decide +kernel
theorem e2_8_ok : checkG2EndPt cp2_8 cp2_9 = true := by decide +kernel

theorem s2_9_0_ok : checkG2Slice cp2_9 0 1 = true := by decide +kernel
theorem s2_9_1_ok : checkG2Slice cp2_9 1 1 = true := by decide +kernel
theorem s2_9_2_ok : checkG2Slice cp2_9 2 1 = true := by decide +kernel
theorem e2_9_ok : checkG2EndPt cp2_9 chkPt3 = true := by decide +kernel


end C94.Cert
