-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s4_9_0_ok : checkG2Slice cp4_9 0 1 = true := by decide +kernel
theorem s4_9_1_ok : checkG2Slice cp4_9 1 1 = true := by decide +kernel
theorem s4_9_2_ok : checkG2Slice cp4_9 2 1 = true := by decide +kernel
theorem s4_9_3_ok : checkG2Slice cp4_9 3 1 = true := by decide +kernel
theorem s4_9_4_ok : checkG2Slice cp4_9 4 1 = true := by decide +kernel
theorem s4_9_5_ok : checkG2Slice cp4_9 5 1 = true := by decide +kernel
theorem s4_9_6_ok : checkG2Slice cp4_9 6 1 = true := by decide +kernel
theorem s4_9_7_ok : checkG2Slice cp4_9 7 1 = true := by decide +kernel
theorem s4_9_8_ok : checkG2Slice cp4_9 8 1 = true := by decide +kernel
theorem s4_9_9_ok : checkG2Slice cp4_9 9 1 = true := by decide +kernel
theorem s4_9_10_ok : checkG2Slice cp4_9 10 1 = true := by decide +kernel
theorem s4_9_11_ok : checkG2Slice cp4_9 11 1 = true := by decide +kernel
theorem s4_9_12_ok : checkG2Slice cp4_9 12 1 = true := by decide +kernel
theorem s4_9_13_ok : checkG2Slice cp4_9 13 1 = true := by decide +kernel
theorem s4_9_14_ok : checkG2Slice cp4_9 14 1 = true := by decide +kernel
theorem s4_9_15_ok : checkG2Slice cp4_9 15 1 = true := by decide +kernel
theorem s4_9_16_ok : checkG2Slice cp4_9 16 1 = true := by decide +kernel
theorem s4_9_17_ok : checkG2Slice cp4_9 17 1 = true := by decide +kernel
theorem s4_9_18_ok : checkG2Slice cp4_9 18 1 = true := by decide +kernel
theorem s4_9_19_ok : checkG2Slice cp4_9 19 1 = true := by decide +kernel
theorem s4_9_20_ok : checkG2Slice cp4_9 20 1 = true := by decide +kernel
theorem s4_9_21_ok : checkG2Slice cp4_9 21 1 = true := by decide +kernel
theorem s4_9_22_ok : checkG2Slice cp4_9 22 1 = true := by decide +kernel
theorem s4_9_23_ok : checkG2Slice cp4_9 23 1 = true := by decide +kernel
theorem s4_9_24_ok : checkG2Slice cp4_9 24 1 = true := by decide +kernel
theorem s4_9_25_ok : checkG2Slice cp4_9 25 1 = true := by decide +kernel
theorem s4_9_26_ok : checkG2Slice cp4_9 26 1 = true := by decide +kernel
theorem s4_9_27_ok : checkG2Slice cp4_9 27 1 = true := by decide +kernel
theorem s4_9_28_ok : checkG2Slice cp4_9 28 1 = true := by decide +kernel
theorem s4_9_29_ok : checkG2Slice cp4_9 29 1 = true := by decide +kernel
theorem s4_9_30_ok : checkG2Slice cp4_9 30 1 = true := by decide +kernel
theorem e4_9_ok : checkG2EndPt cp4_9 cp4_10 = true := by decide +kernel


end C94.Cert
