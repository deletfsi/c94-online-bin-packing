-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_9_0_ok : checkG2Slice cp1_9 0 11 = true := by decide +kernel
theorem s1_9_1_ok : checkG2Slice cp1_9 11 2 = true := by decide +kernel
theorem s1_9_2_ok : checkG2Slice cp1_9 13 2 = true := by decide +kernel
theorem s1_9_3_ok : checkG2Slice cp1_9 15 1 = true := by decide +kernel
theorem s1_9_4_ok : checkG2Slice cp1_9 16 1 = true := by decide +kernel
theorem s1_9_5_ok : checkG2Slice cp1_9 17 1 = true := by decide +kernel
theorem s1_9_6_ok : checkG2Slice cp1_9 18 1 = true := by decide +kernel
theorem s1_9_7_ok : checkG2Slice cp1_9 19 1 = true := by decide +kernel
theorem s1_9_8_ok : checkG2Slice cp1_9 20 1 = true := by decide +kernel
theorem e1_9_ok : checkG2EndPt cp1_9 chkPt2 = true := by decide +kernel


end C94.Cert
