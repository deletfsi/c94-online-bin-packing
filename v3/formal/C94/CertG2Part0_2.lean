-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data0

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s0_4_0_ok : checkG2Slice cp0_4 0 15 = true := by decide +kernel
theorem s0_4_1_ok : checkG2Slice cp0_4 15 15 = true := by decide +kernel
theorem s0_4_2_ok : checkG2Slice cp0_4 30 15 = true := by decide +kernel
theorem s0_4_3_ok : checkG2Slice cp0_4 45 15 = true := by decide +kernel
theorem s0_4_4_ok : checkG2Slice cp0_4 60 15 = true := by decide +kernel
theorem s0_4_5_ok : checkG2Slice cp0_4 75 15 = true := by decide +kernel
theorem s0_4_6_ok : checkG2Slice cp0_4 90 10 = true := by decide +kernel
theorem e0_4_ok : checkG2EndPt cp0_4 cp0_5 = true := by decide +kernel

theorem s0_5_0_ok : checkG2Slice cp0_5 0 15 = true := by decide +kernel
theorem s0_5_1_ok : checkG2Slice cp0_5 15 15 = true := by decide +kernel
theorem s0_5_2_ok : checkG2Slice cp0_5 30 15 = true := by decide +kernel
theorem s0_5_3_ok : checkG2Slice cp0_5 45 15 = true := by decide +kernel
theorem s0_5_4_ok : checkG2Slice cp0_5 60 15 = true := by decide +kernel
theorem s0_5_5_ok : checkG2Slice cp0_5 75 15 = true := by decide +kernel
theorem s0_5_6_ok : checkG2Slice cp0_5 90 10 = true := by decide +kernel
theorem e0_5_ok : checkG2EndPt cp0_5 cp0_6 = true := by decide +kernel


end C94.Cert
