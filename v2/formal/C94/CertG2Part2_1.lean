-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_4_0_ok : checkG2Slice cp2_4 0 1 = true := by decide +kernel
theorem e2_4_ok : checkG2EndPt cp2_4 cp2_5 = true := by decide +kernel

theorem s2_5_0_ok : checkG2Slice cp2_5 0 1 = true := by decide +kernel
theorem s2_5_1_ok : checkG2Slice cp2_5 1 3 = true := by decide +kernel
theorem s2_5_2_ok : checkG2Slice cp2_5 4 1 = true := by decide +kernel
theorem e2_5_ok : checkG2EndPt cp2_5 cp2_6 = true := by decide +kernel

theorem s2_6_0_ok : checkG2Slice cp2_6 0 1 = true := by decide +kernel
theorem s2_6_1_ok : checkG2Slice cp2_6 1 1 = true := by decide +kernel
theorem s2_6_2_ok : checkG2Slice cp2_6 2 1 = true := by decide +kernel
theorem e2_6_ok : checkG2EndPt cp2_6 cp2_7 = true := by decide +kernel

theorem s2_7_0_ok : checkG2Slice cp2_7 0 1 = true := by decide +kernel
theorem e2_7_ok : checkG2EndPt cp2_7 cp2_8 = true := by decide +kernel


end C94.Cert
