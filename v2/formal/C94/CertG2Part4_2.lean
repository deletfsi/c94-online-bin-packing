-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s4_6_0_ok : checkG2Slice cp4_6 0 15 = true := by decide +kernel
theorem s4_6_1_ok : checkG2Slice cp4_6 15 15 = true := by decide +kernel
theorem s4_6_2_ok : checkG2Slice cp4_6 30 15 = true := by decide +kernel
theorem s4_6_3_ok : checkG2Slice cp4_6 45 15 = true := by decide +kernel
theorem s4_6_4_ok : checkG2Slice cp4_6 60 15 = true := by decide +kernel
theorem s4_6_5_ok : checkG2Slice cp4_6 75 5 = true := by decide +kernel
theorem e4_6_ok : checkG2EndPt cp4_6 cp4_7 = true := by decide +kernel

theorem s4_7_0_ok : checkG2Slice cp4_7 0 15 = true := by decide +kernel
theorem s4_7_1_ok : checkG2Slice cp4_7 15 15 = true := by decide +kernel
theorem s4_7_2_ok : checkG2Slice cp4_7 30 15 = true := by decide +kernel
theorem s4_7_3_ok : checkG2Slice cp4_7 45 15 = true := by decide +kernel
theorem s4_7_4_ok : checkG2Slice cp4_7 60 15 = true := by decide +kernel
theorem s4_7_5_ok : checkG2Slice cp4_7 75 5 = true := by decide +kernel
theorem e4_7_ok : checkG2EndPt cp4_7 cp4_8 = true := by decide +kernel


end C94.Cert
