-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data0

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s0_0_0_ok : checkG2Slice cp0Data 0 15 = true := by decide +kernel
theorem s0_0_1_ok : checkG2Slice cp0Data 15 15 = true := by decide +kernel
theorem s0_0_2_ok : checkG2Slice cp0Data 30 15 = true := by decide +kernel
theorem s0_0_3_ok : checkG2Slice cp0Data 45 15 = true := by decide +kernel
theorem s0_0_4_ok : checkG2Slice cp0Data 60 15 = true := by decide +kernel
theorem s0_0_5_ok : checkG2Slice cp0Data 75 15 = true := by decide +kernel
theorem s0_0_6_ok : checkG2Slice cp0Data 90 10 = true := by decide +kernel
theorem e0_0_ok : checkG2EndPt cp0Data cp0_1 = true := by decide +kernel

theorem s0_1_0_ok : checkG2Slice cp0_1 0 15 = true := by decide +kernel
theorem s0_1_1_ok : checkG2Slice cp0_1 15 15 = true := by decide +kernel
theorem s0_1_2_ok : checkG2Slice cp0_1 30 15 = true := by decide +kernel
theorem s0_1_3_ok : checkG2Slice cp0_1 45 15 = true := by decide +kernel
theorem s0_1_4_ok : checkG2Slice cp0_1 60 15 = true := by decide +kernel
theorem s0_1_5_ok : checkG2Slice cp0_1 75 15 = true := by decide +kernel
theorem s0_1_6_ok : checkG2Slice cp0_1 90 10 = true := by decide +kernel
theorem e0_1_ok : checkG2EndPt cp0_1 cp0_2 = true := by decide +kernel


end C94.Cert
