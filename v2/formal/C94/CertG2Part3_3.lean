-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_9_0_ok : checkG2Slice cp3_9 0 1 = true := by decide +kernel
theorem s3_9_1_ok : checkG2Slice cp3_9 1 2 = true := by decide +kernel
theorem s3_9_2_ok : checkG2Slice cp3_9 3 1 = true := by decide +kernel
theorem s3_9_3_ok : checkG2Slice cp3_9 4 15 = true := by decide +kernel
theorem s3_9_4_ok : checkG2Slice cp3_9 19 15 = true := by decide +kernel
theorem s3_9_5_ok : checkG2Slice cp3_9 34 15 = true := by decide +kernel
theorem s3_9_6_ok : checkG2Slice cp3_9 49 15 = true := by decide +kernel
theorem s3_9_7_ok : checkG2Slice cp3_9 64 2 = true := by decide +kernel
theorem e3_9_ok : checkG2EndPt cp3_9 cp3_10 = true := by decide +kernel

theorem s3_10_0_ok : checkG2Slice cp3_10 0 6 = true := by decide +kernel
theorem s3_10_1_ok : checkG2Slice cp3_10 6 1 = true := by decide +kernel
theorem s3_10_2_ok : checkG2Slice cp3_10 7 1 = true := by decide +kernel
theorem s3_10_3_ok : checkG2Slice cp3_10 8 1 = true := by decide +kernel
theorem s3_10_4_ok : checkG2Slice cp3_10 9 1 = true := by decide +kernel
theorem s3_10_5_ok : checkG2Slice cp3_10 10 4 = true := by decide +kernel
theorem s3_10_6_ok : checkG2Slice cp3_10 14 15 = true := by decide +kernel
theorem s3_10_7_ok : checkG2Slice cp3_10 29 15 = true := by decide +kernel
theorem s3_10_8_ok : checkG2Slice cp3_10 44 15 = true := by decide +kernel
theorem s3_10_9_ok : checkG2Slice cp3_10 59 15 = true := by decide +kernel
theorem s3_10_10_ok : checkG2Slice cp3_10 74 15 = true := by decide +kernel
theorem s3_10_11_ok : checkG2Slice cp3_10 89 11 = true := by decide +kernel
theorem e3_10_ok : checkG2EndPt cp3_10 cp3_11 = true := by decide +kernel


end C94.Cert
