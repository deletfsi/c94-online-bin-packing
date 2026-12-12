-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_6_0_ok : checkG2Slice cp3_6 0 1 = true := by decide +kernel
theorem s3_6_1_ok : checkG2Slice cp3_6 1 1 = true := by decide +kernel
theorem e3_6_ok : checkG2EndPt cp3_6 cp3_7 = true := by decide +kernel

theorem s3_7_0_ok : checkG2Slice cp3_7 0 1 = true := by decide +kernel
theorem s3_7_1_ok : checkG2Slice cp3_7 1 1 = true := by decide +kernel
theorem e3_7_ok : checkG2EndPt cp3_7 cp3_8 = true := by decide +kernel

theorem s3_8_0_ok : checkG2Slice cp3_8 0 1 = true := by decide +kernel
theorem s3_8_1_ok : checkG2Slice cp3_8 1 1 = true := by decide +kernel
theorem e3_8_ok : checkG2EndPt cp3_8 cp3_9 = true := by decide +kernel


end C94.Cert
