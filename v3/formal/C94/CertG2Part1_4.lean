-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_8_0_ok : checkG2Slice cp1_8 0 15 = true := by decide +kernel
theorem s1_8_1_ok : checkG2Slice cp1_8 15 15 = true := by decide +kernel
theorem s1_8_2_ok : checkG2Slice cp1_8 30 5 = true := by decide +kernel
theorem s1_8_3_ok : checkG2Slice cp1_8 35 15 = true := by decide +kernel
theorem s1_8_4_ok : checkG2Slice cp1_8 50 15 = true := by decide +kernel
theorem s1_8_5_ok : checkG2Slice cp1_8 65 15 = true := by decide +kernel
theorem s1_8_6_ok : checkG2Slice cp1_8 80 12 = true := by decide +kernel
theorem e1_8_ok : checkG2EndPt cp1_8 chkPt2 = true := by decide +kernel


end C94.Cert
