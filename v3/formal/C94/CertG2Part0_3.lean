-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data0

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s0_6_0_ok : checkG2Slice cp0_6 0 15 = true := by decide +kernel
theorem s0_6_1_ok : checkG2Slice cp0_6 15 15 = true := by decide +kernel
theorem s0_6_2_ok : checkG2Slice cp0_6 30 15 = true := by decide +kernel
theorem s0_6_3_ok : checkG2Slice cp0_6 45 15 = true := by decide +kernel
theorem s0_6_4_ok : checkG2Slice cp0_6 60 15 = true := by decide +kernel
theorem s0_6_5_ok : checkG2Slice cp0_6 75 15 = true := by decide +kernel
theorem s0_6_6_ok : checkG2Slice cp0_6 90 10 = true := by decide +kernel
theorem e0_6_ok : checkG2EndPt cp0_6 cp0_7 = true := by decide +kernel

theorem s0_7_0_ok : checkG2Slice cp0_7 0 15 = true := by decide +kernel
theorem s0_7_1_ok : checkG2Slice cp0_7 15 15 = true := by decide +kernel
theorem s0_7_2_ok : checkG2Slice cp0_7 30 15 = true := by decide +kernel
theorem s0_7_3_ok : checkG2Slice cp0_7 45 15 = true := by decide +kernel
theorem s0_7_4_ok : checkG2Slice cp0_7 60 15 = true := by decide +kernel
theorem s0_7_5_ok : checkG2Slice cp0_7 75 15 = true := by decide +kernel
theorem s0_7_6_ok : checkG2Slice cp0_7 90 10 = true := by decide +kernel
theorem e0_7_ok : checkG2EndPt cp0_7 cp0_8 = true := by decide +kernel


end C94.Cert
