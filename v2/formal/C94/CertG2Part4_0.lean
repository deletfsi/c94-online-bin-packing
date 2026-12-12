-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s4_0_0_ok : checkG2Slice chkPt4 0 15 = true := by decide +kernel
theorem s4_0_1_ok : checkG2Slice chkPt4 15 15 = true := by decide +kernel
theorem s4_0_2_ok : checkG2Slice chkPt4 30 15 = true := by decide +kernel
theorem s4_0_3_ok : checkG2Slice chkPt4 45 15 = true := by decide +kernel
theorem s4_0_4_ok : checkG2Slice chkPt4 60 15 = true := by decide +kernel
theorem s4_0_5_ok : checkG2Slice chkPt4 75 5 = true := by decide +kernel
theorem e4_0_ok : checkG2EndPt chkPt4 cp4_1 = true := by decide +kernel

theorem s4_1_0_ok : checkG2Slice cp4_1 0 15 = true := by decide +kernel
theorem s4_1_1_ok : checkG2Slice cp4_1 15 15 = true := by decide +kernel
theorem s4_1_2_ok : checkG2Slice cp4_1 30 15 = true := by decide +kernel
theorem s4_1_3_ok : checkG2Slice cp4_1 45 15 = true := by decide +kernel
theorem s4_1_4_ok : checkG2Slice cp4_1 60 15 = true := by decide +kernel
theorem s4_1_5_ok : checkG2Slice cp4_1 75 5 = true := by decide +kernel
theorem e4_1_ok : checkG2EndPt cp4_1 cp4_2 = true := by decide +kernel

theorem s4_2_0_ok : checkG2Slice cp4_2 0 15 = true := by decide +kernel
theorem s4_2_1_ok : checkG2Slice cp4_2 15 15 = true := by decide +kernel
theorem s4_2_2_ok : checkG2Slice cp4_2 30 15 = true := by decide +kernel
theorem s4_2_3_ok : checkG2Slice cp4_2 45 15 = true := by decide +kernel
theorem s4_2_4_ok : checkG2Slice cp4_2 60 15 = true := by decide +kernel
theorem s4_2_5_ok : checkG2Slice cp4_2 75 5 = true := by decide +kernel
theorem e4_2_ok : checkG2EndPt cp4_2 cp4_3 = true := by decide +kernel


end C94.Cert
