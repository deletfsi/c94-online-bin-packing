-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data1

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s1_0_0_ok : checkG2Slice chkPt1 0 15 = true := by decide +kernel
theorem s1_0_1_ok : checkG2Slice chkPt1 15 15 = true := by decide +kernel
theorem s1_0_2_ok : checkG2Slice chkPt1 30 15 = true := by decide +kernel
theorem s1_0_3_ok : checkG2Slice chkPt1 45 15 = true := by decide +kernel
theorem s1_0_4_ok : checkG2Slice chkPt1 60 15 = true := by decide +kernel
theorem s1_0_5_ok : checkG2Slice chkPt1 75 15 = true := by decide +kernel
theorem s1_0_6_ok : checkG2Slice chkPt1 90 10 = true := by decide +kernel
theorem e1_0_ok : checkG2EndPt chkPt1 cp1_1 = true := by decide +kernel

theorem s1_1_0_ok : checkG2Slice cp1_1 0 15 = true := by decide +kernel
theorem s1_1_1_ok : checkG2Slice cp1_1 15 15 = true := by decide +kernel
theorem s1_1_2_ok : checkG2Slice cp1_1 30 15 = true := by decide +kernel
theorem s1_1_3_ok : checkG2Slice cp1_1 45 15 = true := by decide +kernel
theorem s1_1_4_ok : checkG2Slice cp1_1 60 15 = true := by decide +kernel
theorem s1_1_5_ok : checkG2Slice cp1_1 75 15 = true := by decide +kernel
theorem s1_1_6_ok : checkG2Slice cp1_1 90 10 = true := by decide +kernel
theorem e1_1_ok : checkG2EndPt cp1_1 cp1_2 = true := by decide +kernel

theorem s1_2_0_ok : checkG2Slice cp1_2 0 15 = true := by decide +kernel
theorem s1_2_1_ok : checkG2Slice cp1_2 15 15 = true := by decide +kernel
theorem s1_2_2_ok : checkG2Slice cp1_2 30 15 = true := by decide +kernel
theorem s1_2_3_ok : checkG2Slice cp1_2 45 15 = true := by decide +kernel
theorem s1_2_4_ok : checkG2Slice cp1_2 60 15 = true := by decide +kernel
theorem s1_2_5_ok : checkG2Slice cp1_2 75 15 = true := by decide +kernel
theorem s1_2_6_ok : checkG2Slice cp1_2 90 10 = true := by decide +kernel
theorem e1_2_ok : checkG2EndPt cp1_2 cp1_3 = true := by decide +kernel


end C94.Cert
