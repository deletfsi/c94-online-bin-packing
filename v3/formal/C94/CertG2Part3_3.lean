-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_6_0_ok : checkG2Slice cp3_6 0 1 = true := by decide +kernel
theorem s3_6_1_ok : checkG2Slice cp3_6 1 1 = true := by decide +kernel
theorem s3_6_2_ok : checkG2Slice cp3_6 2 1 = true := by decide +kernel
theorem s3_6_3_ok : checkG2Slice cp3_6 3 1 = true := by decide +kernel
theorem s3_6_4_ok : checkG2Slice cp3_6 4 1 = true := by decide +kernel
theorem s3_6_5_ok : checkG2Slice cp3_6 5 1 = true := by decide +kernel
theorem s3_6_6_ok : checkG2Slice cp3_6 6 1 = true := by decide +kernel
theorem s3_6_7_ok : checkG2Slice cp3_6 7 1 = true := by decide +kernel
theorem s3_6_8_ok : checkG2Slice cp3_6 8 1 = true := by decide +kernel
theorem s3_6_9_ok : checkG2Slice cp3_6 9 1 = true := by decide +kernel
theorem s3_6_10_ok : checkG2Slice cp3_6 10 1 = true := by decide +kernel
theorem e3_6_ok : checkG2EndPt cp3_6 cp3_7 = true := by decide +kernel

theorem s3_7_0_ok : checkG2Slice cp3_7 0 1 = true := by decide +kernel
theorem s3_7_1_ok : checkG2Slice cp3_7 1 1 = true := by decide +kernel
theorem s3_7_2_ok : checkG2Slice cp3_7 2 1 = true := by decide +kernel
theorem s3_7_3_ok : checkG2Slice cp3_7 3 1 = true := by decide +kernel
theorem s3_7_4_ok : checkG2Slice cp3_7 4 1 = true := by decide +kernel
theorem s3_7_5_ok : checkG2Slice cp3_7 5 2 = true := by decide +kernel
theorem s3_7_6_ok : checkG2Slice cp3_7 7 15 = true := by decide +kernel
theorem s3_7_7_ok : checkG2Slice cp3_7 22 15 = true := by decide +kernel
theorem s3_7_8_ok : checkG2Slice cp3_7 37 15 = true := by decide +kernel
theorem s3_7_9_ok : checkG2Slice cp3_7 52 15 = true := by decide +kernel
theorem s3_7_10_ok : checkG2Slice cp3_7 67 15 = true := by decide +kernel
theorem s3_7_11_ok : checkG2Slice cp3_7 82 15 = true := by decide +kernel
theorem s3_7_12_ok : checkG2Slice cp3_7 97 3 = true := by decide +kernel
theorem e3_7_ok : checkG2EndPt cp3_7 cp3_8 = true := by decide +kernel


end C94.Cert
