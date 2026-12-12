-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_11_0_ok : checkG2Slice cp3_11 0 15 = true := by decide +kernel
theorem s3_11_1_ok : checkG2Slice cp3_11 15 15 = true := by decide +kernel
theorem s3_11_2_ok : checkG2Slice cp3_11 30 15 = true := by decide +kernel
theorem s3_11_3_ok : checkG2Slice cp3_11 45 15 = true := by decide +kernel
theorem s3_11_4_ok : checkG2Slice cp3_11 60 15 = true := by decide +kernel
theorem s3_11_5_ok : checkG2Slice cp3_11 75 15 = true := by decide +kernel
theorem s3_11_6_ok : checkG2Slice cp3_11 90 10 = true := by decide +kernel
theorem e3_11_ok : checkG2EndPt cp3_11 cp3_12 = true := by decide +kernel

theorem s3_12_0_ok : checkG2Slice cp3_12 0 5 = true := by decide +kernel
theorem s3_12_1_ok : checkG2Slice cp3_12 5 5 = true := by decide +kernel
theorem s3_12_2_ok : checkG2Slice cp3_12 10 10 = true := by decide +kernel
theorem s3_12_3_ok : checkG2Slice cp3_12 20 15 = true := by decide +kernel
theorem s3_12_4_ok : checkG2Slice cp3_12 35 15 = true := by decide +kernel
theorem s3_12_5_ok : checkG2Slice cp3_12 50 15 = true := by decide +kernel
theorem s3_12_6_ok : checkG2Slice cp3_12 65 15 = true := by decide +kernel
theorem s3_12_7_ok : checkG2Slice cp3_12 80 15 = true := by decide +kernel
theorem s3_12_8_ok : checkG2Slice cp3_12 95 5 = true := by decide +kernel
theorem e3_12_ok : checkG2EndPt cp3_12 cp3_13 = true := by decide +kernel


end C94.Cert
