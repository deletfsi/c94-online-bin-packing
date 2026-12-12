-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data0

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s0_2_0_ok : checkG2Slice cp0_2 0 15 = true := by decide +kernel
theorem s0_2_1_ok : checkG2Slice cp0_2 15 15 = true := by decide +kernel
theorem s0_2_2_ok : checkG2Slice cp0_2 30 15 = true := by decide +kernel
theorem s0_2_3_ok : checkG2Slice cp0_2 45 15 = true := by decide +kernel
theorem s0_2_4_ok : checkG2Slice cp0_2 60 15 = true := by decide +kernel
theorem s0_2_5_ok : checkG2Slice cp0_2 75 15 = true := by decide +kernel
theorem s0_2_6_ok : checkG2Slice cp0_2 90 10 = true := by decide +kernel
theorem e0_2_ok : checkG2EndPt cp0_2 cp0_3 = true := by decide +kernel

theorem s0_3_0_ok : checkG2Slice cp0_3 0 15 = true := by decide +kernel
theorem s0_3_1_ok : checkG2Slice cp0_3 15 15 = true := by decide +kernel
theorem s0_3_2_ok : checkG2Slice cp0_3 30 15 = true := by decide +kernel
theorem s0_3_3_ok : checkG2Slice cp0_3 45 15 = true := by decide +kernel
theorem s0_3_4_ok : checkG2Slice cp0_3 60 15 = true := by decide +kernel
theorem s0_3_5_ok : checkG2Slice cp0_3 75 15 = true := by decide +kernel
theorem s0_3_6_ok : checkG2Slice cp0_3 90 10 = true := by decide +kernel
theorem e0_3_ok : checkG2EndPt cp0_3 cp0_4 = true := by decide +kernel


end C94.Cert
