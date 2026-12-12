-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_8_0_ok : checkG2Slice cp3_8 0 15 = true := by decide +kernel
theorem s3_8_1_ok : checkG2Slice cp3_8 15 15 = true := by decide +kernel
theorem s3_8_2_ok : checkG2Slice cp3_8 30 15 = true := by decide +kernel
theorem s3_8_3_ok : checkG2Slice cp3_8 45 15 = true := by decide +kernel
theorem s3_8_4_ok : checkG2Slice cp3_8 60 15 = true := by decide +kernel
theorem s3_8_5_ok : checkG2Slice cp3_8 75 15 = true := by decide +kernel
theorem s3_8_6_ok : checkG2Slice cp3_8 90 10 = true := by decide +kernel
theorem e3_8_ok : checkG2EndPt cp3_8 cp3_9 = true := by decide +kernel

theorem s3_9_0_ok : checkG2Slice cp3_9 0 4 = true := by decide +kernel
theorem s3_9_1_ok : checkG2Slice cp3_9 4 7 = true := by decide +kernel
theorem s3_9_2_ok : checkG2Slice cp3_9 11 15 = true := by decide +kernel
theorem s3_9_3_ok : checkG2Slice cp3_9 26 15 = true := by decide +kernel
theorem s3_9_4_ok : checkG2Slice cp3_9 41 15 = true := by decide +kernel
theorem s3_9_5_ok : checkG2Slice cp3_9 56 15 = true := by decide +kernel
theorem s3_9_6_ok : checkG2Slice cp3_9 71 15 = true := by decide +kernel
theorem s3_9_7_ok : checkG2Slice cp3_9 86 14 = true := by decide +kernel
theorem e3_9_ok : checkG2EndPt cp3_9 cp3_10 = true := by decide +kernel


end C94.Cert
