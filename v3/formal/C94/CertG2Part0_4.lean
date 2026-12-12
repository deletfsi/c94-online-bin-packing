-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data0

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s0_8_0_ok : checkG2Slice cp0_8 0 15 = true := by decide +kernel
theorem s0_8_1_ok : checkG2Slice cp0_8 15 15 = true := by decide +kernel
theorem s0_8_2_ok : checkG2Slice cp0_8 30 10 = true := by decide +kernel
theorem e0_8_ok : checkG2EndPt cp0_8 chkPt1 = true := by decide +kernel


end C94.Cert
