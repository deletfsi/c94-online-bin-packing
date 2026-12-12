-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_4_0_ok : checkG2Slice cp3_4 0 1 = true := by decide +kernel
theorem s3_4_1_ok : checkG2Slice cp3_4 1 1 = true := by decide +kernel
theorem s3_4_2_ok : checkG2Slice cp3_4 2 1 = true := by decide +kernel
theorem e3_4_ok : checkG2EndPt cp3_4 cp3_5 = true := by decide +kernel

theorem s3_5_0_ok : checkG2Slice cp3_5 0 1 = true := by decide +kernel
theorem s3_5_1_ok : checkG2Slice cp3_5 1 2 = true := by decide +kernel
theorem s3_5_2_ok : checkG2Slice cp3_5 3 1 = true := by decide +kernel
theorem s3_5_3_ok : checkG2Slice cp3_5 4 13 = true := by decide +kernel
theorem s3_5_4_ok : checkG2Slice cp3_5 17 15 = true := by decide +kernel
theorem s3_5_5_ok : checkG2Slice cp3_5 32 15 = true := by decide +kernel
theorem s3_5_6_ok : checkG2Slice cp3_5 47 15 = true := by decide +kernel
theorem s3_5_7_ok : checkG2Slice cp3_5 62 10 = true := by decide +kernel
theorem s3_5_8_ok : checkG2Slice cp3_5 72 1 = true := by decide +kernel
theorem e3_5_ok : checkG2EndPt cp3_5 cp3_6 = true := by decide +kernel


end C94.Cert
