-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s4_3_0_ok : checkG2Slice cp4_3 0 15 = true := by decide +kernel
theorem s4_3_1_ok : checkG2Slice cp4_3 15 15 = true := by decide +kernel
theorem s4_3_2_ok : checkG2Slice cp4_3 30 15 = true := by decide +kernel
theorem s4_3_3_ok : checkG2Slice cp4_3 45 15 = true := by decide +kernel
theorem s4_3_4_ok : checkG2Slice cp4_3 60 15 = true := by decide +kernel
theorem s4_3_5_ok : checkG2Slice cp4_3 75 5 = true := by decide +kernel
theorem e4_3_ok : checkG2EndPt cp4_3 cp4_4 = true := by decide +kernel

theorem s4_4_0_ok : checkG2Slice cp4_4 0 15 = true := by decide +kernel
theorem s4_4_1_ok : checkG2Slice cp4_4 15 15 = true := by decide +kernel
theorem s4_4_2_ok : checkG2Slice cp4_4 30 15 = true := by decide +kernel
theorem s4_4_3_ok : checkG2Slice cp4_4 45 15 = true := by decide +kernel
theorem s4_4_4_ok : checkG2Slice cp4_4 60 15 = true := by decide +kernel
theorem s4_4_5_ok : checkG2Slice cp4_4 75 5 = true := by decide +kernel
theorem e4_4_ok : checkG2EndPt cp4_4 cp4_5 = true := by decide +kernel

theorem s4_5_0_ok : checkG2Slice cp4_5 0 15 = true := by decide +kernel
theorem s4_5_1_ok : checkG2Slice cp4_5 15 15 = true := by decide +kernel
theorem s4_5_2_ok : checkG2Slice cp4_5 30 15 = true := by decide +kernel
theorem s4_5_3_ok : checkG2Slice cp4_5 45 15 = true := by decide +kernel
theorem s4_5_4_ok : checkG2Slice cp4_5 60 15 = true := by decide +kernel
theorem s4_5_5_ok : checkG2Slice cp4_5 75 5 = true := by decide +kernel
theorem e4_5_ok : checkG2EndPt cp4_5 cp4_6 = true := by decide +kernel


end C94.Cert
