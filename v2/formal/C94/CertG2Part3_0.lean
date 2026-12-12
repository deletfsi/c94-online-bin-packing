-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_0_0_ok : checkG2Slice chkPt3 0 4 = true := by decide +kernel
theorem s3_0_1_ok : checkG2Slice chkPt3 4 5 = true := by decide +kernel
theorem s3_0_2_ok : checkG2Slice chkPt3 9 2 = true := by decide +kernel
theorem s3_0_3_ok : checkG2Slice chkPt3 11 1 = true := by decide +kernel
theorem s3_0_4_ok : checkG2Slice chkPt3 12 2 = true := by decide +kernel
theorem s3_0_5_ok : checkG2Slice chkPt3 14 1 = true := by decide +kernel
theorem s3_0_6_ok : checkG2Slice chkPt3 15 4 = true := by decide +kernel
theorem s3_0_7_ok : checkG2Slice chkPt3 19 4 = true := by decide +kernel
theorem s3_0_8_ok : checkG2Slice chkPt3 23 3 = true := by decide +kernel
theorem s3_0_9_ok : checkG2Slice chkPt3 26 3 = true := by decide +kernel
theorem s3_0_10_ok : checkG2Slice chkPt3 29 1 = true := by decide +kernel
theorem s3_0_11_ok : checkG2Slice chkPt3 30 1 = true := by decide +kernel
theorem e3_0_ok : checkG2EndPt chkPt3 cp3_1 = true := by decide +kernel

theorem s3_1_0_ok : checkG2Slice cp3_1 0 1 = true := by decide +kernel
theorem s3_1_1_ok : checkG2Slice cp3_1 1 1 = true := by decide +kernel
theorem s3_1_2_ok : checkG2Slice cp3_1 2 1 = true := by decide +kernel
theorem s3_1_3_ok : checkG2Slice cp3_1 3 1 = true := by decide +kernel
theorem e3_1_ok : checkG2EndPt cp3_1 cp3_2 = true := by decide +kernel

theorem s3_2_0_ok : checkG2Slice cp3_2 0 1 = true := by decide +kernel
theorem s3_2_1_ok : checkG2Slice cp3_2 1 1 = true := by decide +kernel
theorem e3_2_ok : checkG2EndPt cp3_2 cp3_3 = true := by decide +kernel


end C94.Cert
