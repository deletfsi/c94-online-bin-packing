-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_10_0_ok : checkG2Slice cp3_10 0 15 = true := by decide +kernel
theorem s3_10_1_ok : checkG2Slice cp3_10 15 15 = true := by decide +kernel
theorem s3_10_2_ok : checkG2Slice cp3_10 30 15 = true := by decide +kernel
theorem s3_10_3_ok : checkG2Slice cp3_10 45 15 = true := by decide +kernel
theorem s3_10_4_ok : checkG2Slice cp3_10 60 8 = true := by decide +kernel
theorem e3_10_ok : checkG2EndPt cp3_10 chkPt4 = true := by decide +kernel


end C94.Cert
