-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s4_10_0_ok : checkG2Slice cp4_10 0 1 = true := by decide +kernel
theorem s4_10_1_ok : checkG2Slice cp4_10 1 1 = true := by decide +kernel
theorem s4_10_2_ok : checkG2Slice cp4_10 2 1 = true := by decide +kernel
theorem s4_10_3_ok : checkG2Slice cp4_10 3 1 = true := by decide +kernel
theorem s4_10_4_ok : checkG2Slice cp4_10 4 1 = true := by decide +kernel
theorem s4_10_5_ok : checkG2Slice cp4_10 5 1 = true := by decide +kernel
theorem s4_10_6_ok : checkG2Slice cp4_10 6 1 = true := by decide +kernel
theorem s4_10_7_ok : checkG2Slice cp4_10 7 1 = true := by decide +kernel
theorem s4_10_8_ok : checkG2Slice cp4_10 8 1 = true := by decide +kernel
theorem s4_10_9_ok : checkG2Slice cp4_10 9 1 = true := by decide +kernel
theorem s4_10_10_ok : checkG2Slice cp4_10 10 1 = true := by decide +kernel
theorem s4_10_11_ok : checkG2Slice cp4_10 11 1 = true := by decide +kernel
theorem s4_10_12_ok : checkG2Slice cp4_10 12 1 = true := by decide +kernel
theorem e4_10_ok : checkG2EndPt cp4_10 cp4_last = true := by decide +kernel


end C94.Cert
