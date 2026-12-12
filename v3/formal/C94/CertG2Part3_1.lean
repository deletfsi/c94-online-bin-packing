-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data3

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s3_2_0_ok : checkG2Slice cp3_2 0 1 = true := by decide +kernel
theorem s3_2_1_ok : checkG2Slice cp3_2 1 1 = true := by decide +kernel
theorem s3_2_2_ok : checkG2Slice cp3_2 2 1 = true := by decide +kernel
theorem s3_2_3_ok : checkG2Slice cp3_2 3 1 = true := by decide +kernel
theorem e3_2_ok : checkG2EndPt cp3_2 cp3_3 = true := by decide +kernel

theorem s3_3_0_ok : checkG2Slice cp3_3 0 1 = true := by decide +kernel
theorem s3_3_1_ok : checkG2Slice cp3_3 1 1 = true := by decide +kernel
theorem s3_3_2_ok : checkG2Slice cp3_3 2 1 = true := by decide +kernel
theorem s3_3_3_ok : checkG2Slice cp3_3 3 1 = true := by decide +kernel
theorem e3_3_ok : checkG2EndPt cp3_3 cp3_4 = true := by decide +kernel


end C94.Cert
