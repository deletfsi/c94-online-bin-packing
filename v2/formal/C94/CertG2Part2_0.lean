-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_0_0_ok : checkG2Slice chkPt2 0 1 = true := by decide +kernel
theorem s2_0_1_ok : checkG2Slice chkPt2 1 1 = true := by decide +kernel
theorem s2_0_2_ok : checkG2Slice chkPt2 2 1 = true := by decide +kernel
theorem s2_0_3_ok : checkG2Slice chkPt2 3 1 = true := by decide +kernel
theorem e2_0_ok : checkG2EndPt chkPt2 cp2_1 = true := by decide +kernel

theorem s2_1_0_ok : checkG2Slice cp2_1 0 1 = true := by decide +kernel
theorem e2_1_ok : checkG2EndPt cp2_1 cp2_2 = true := by decide +kernel

theorem s2_2_0_ok : checkG2Slice cp2_2 0 1 = true := by decide +kernel
theorem e2_2_ok : checkG2EndPt cp2_2 cp2_3 = true := by decide +kernel

theorem s2_3_0_ok : checkG2Slice cp2_3 0 1 = true := by decide +kernel
theorem s2_3_1_ok : checkG2Slice cp2_3 1 1 = true := by decide +kernel
theorem s2_3_2_ok : checkG2Slice cp2_3 2 1 = true := by decide +kernel
theorem e2_3_ok : checkG2EndPt cp2_3 cp2_4 = true := by decide +kernel


end C94.Cert
