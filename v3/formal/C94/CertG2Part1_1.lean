-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_2_0_ok : checkG2Slice cp1_2 0 15 = true := by decide +kernel
theorem s1_2_1_ok : checkG2Slice cp1_2 15 15 = true := by decide +kernel
theorem s1_2_2_ok : checkG2Slice cp1_2 30 15 = true := by decide +kernel
theorem s1_2_3_ok : checkG2Slice cp1_2 45 15 = true := by decide +kernel
theorem s1_2_4_ok : checkG2Slice cp1_2 60 15 = true := by decide +kernel
theorem s1_2_5_ok : checkG2Slice cp1_2 75 15 = true := by decide +kernel
theorem s1_2_6_ok : checkG2Slice cp1_2 90 10 = true := by decide +kernel
theorem e1_2_ok : checkG2EndPt cp1_2 cp1_3 = true := by decide +kernel

theorem s1_3_0_ok : checkG2Slice cp1_3 0 15 = true := by decide +kernel
theorem s1_3_1_ok : checkG2Slice cp1_3 15 15 = true := by decide +kernel
theorem s1_3_2_ok : checkG2Slice cp1_3 30 15 = true := by decide +kernel
theorem s1_3_3_ok : checkG2Slice cp1_3 45 15 = true := by decide +kernel
theorem s1_3_4_ok : checkG2Slice cp1_3 60 15 = true := by decide +kernel
theorem s1_3_5_ok : checkG2Slice cp1_3 75 15 = true := by decide +kernel
theorem s1_3_6_ok : checkG2Slice cp1_3 90 10 = true := by decide +kernel
theorem e1_3_ok : checkG2EndPt cp1_3 cp1_4 = true := by decide +kernel


end C94.Cert
