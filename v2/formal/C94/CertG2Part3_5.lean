-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_13_0_ok : checkG2Slice cp3_13 0 15 = true := by decide +kernel
theorem s3_13_1_ok : checkG2Slice cp3_13 15 15 = true := by decide +kernel
theorem s3_13_2_ok : checkG2Slice cp3_13 30 15 = true := by decide +kernel
theorem s3_13_3_ok : checkG2Slice cp3_13 45 15 = true := by decide +kernel
theorem s3_13_4_ok : checkG2Slice cp3_13 60 15 = true := by decide +kernel
theorem s3_13_5_ok : checkG2Slice cp3_13 75 11 = true := by decide +kernel
theorem e3_13_ok : checkG2EndPt cp3_13 chkPt4 = true := by decide +kernel


end C94.Cert
