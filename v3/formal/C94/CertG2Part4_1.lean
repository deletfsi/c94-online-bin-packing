-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s4_2_0_ok : checkG2Slice cp4_2 0 15 = true := by decide +kernel
theorem s4_2_1_ok : checkG2Slice cp4_2 15 15 = true := by decide +kernel
theorem s4_2_2_ok : checkG2Slice cp4_2 30 15 = true := by decide +kernel
theorem s4_2_3_ok : checkG2Slice cp4_2 45 15 = true := by decide +kernel
theorem s4_2_4_ok : checkG2Slice cp4_2 60 15 = true := by decide +kernel
theorem s4_2_5_ok : checkG2Slice cp4_2 75 5 = true := by decide +kernel
theorem e4_2_ok : checkG2EndPt cp4_2 cp4_3 = true := by decide +kernel

theorem s4_3_0_ok : checkG2Slice cp4_3 0 15 = true := by decide +kernel
theorem s4_3_1_ok : checkG2Slice cp4_3 15 15 = true := by decide +kernel
theorem s4_3_2_ok : checkG2Slice cp4_3 30 15 = true := by decide +kernel
theorem s4_3_3_ok : checkG2Slice cp4_3 45 15 = true := by decide +kernel
theorem s4_3_4_ok : checkG2Slice cp4_3 60 15 = true := by decide +kernel
theorem s4_3_5_ok : checkG2Slice cp4_3 75 5 = true := by decide +kernel
theorem e4_3_ok : checkG2EndPt cp4_3 cp4_4 = true := by decide +kernel


end C94.Cert
