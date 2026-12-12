-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s4_8_0_ok : checkG2Slice cp4_8 0 15 = true := by decide +kernel
theorem s4_8_1_ok : checkG2Slice cp4_8 15 15 = true := by decide +kernel
theorem s4_8_2_ok : checkG2Slice cp4_8 30 14 = true := by decide +kernel
theorem s4_8_3_ok : checkG2Slice cp4_8 44 8 = true := by decide +kernel
theorem s4_8_4_ok : checkG2Slice cp4_8 52 5 = true := by decide +kernel
theorem s4_8_5_ok : checkG2Slice cp4_8 57 3 = true := by decide +kernel
theorem s4_8_6_ok : checkG2Slice cp4_8 60 3 = true := by decide +kernel
theorem s4_8_7_ok : checkG2Slice cp4_8 63 3 = true := by decide +kernel
theorem s4_8_8_ok : checkG2Slice cp4_8 66 2 = true := by decide +kernel
theorem s4_8_9_ok : checkG2Slice cp4_8 68 2 = true := by decide +kernel
theorem s4_8_10_ok : checkG2Slice cp4_8 70 2 = true := by decide +kernel
theorem s4_8_11_ok : checkG2Slice cp4_8 72 2 = true := by decide +kernel
theorem s4_8_12_ok : checkG2Slice cp4_8 74 2 = true := by decide +kernel
theorem s4_8_13_ok : checkG2Slice cp4_8 76 1 = true := by decide +kernel
theorem s4_8_14_ok : checkG2Slice cp4_8 77 1 = true := by decide +kernel
theorem s4_8_15_ok : checkG2Slice cp4_8 78 1 = true := by decide +kernel
theorem s4_8_16_ok : checkG2Slice cp4_8 79 1 = true := by decide +kernel
theorem e4_8_ok : checkG2EndPt cp4_8 cp4_9 = true := by decide +kernel


end C94.Cert
