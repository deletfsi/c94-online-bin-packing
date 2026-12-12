-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data2

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem s2_19_0_ok : checkG2Slice cp2_19 0 1 = true := by decide +kernel
theorem s2_19_1_ok : checkG2Slice cp2_19 1 1 = true := by decide +kernel
theorem s2_19_2_ok : checkG2Slice cp2_19 2 1 = true := by decide +kernel
theorem s2_19_3_ok : checkG2Slice cp2_19 3 1 = true := by decide +kernel
theorem s2_19_4_ok : checkG2Slice cp2_19 4 1 = true := by decide +kernel
theorem s2_19_5_ok : checkG2Slice cp2_19 5 6 = true := by decide +kernel
theorem s2_19_6_ok : checkG2Slice cp2_19 11 3 = true := by decide +kernel
theorem e2_19_ok : checkG2EndPt cp2_19 cp2_20 = true := by decide +kernel

theorem s2_20_0_ok : checkG2Slice cp2_20 0 1 = true := by decide +kernel
theorem s2_20_1_ok : checkG2Slice cp2_20 1 1 = true := by decide +kernel
theorem s2_20_2_ok : checkG2Slice cp2_20 2 1 = true := by decide +kernel
theorem e2_20_ok : checkG2EndPt cp2_20 chkPt3 = true := by decide +kernel


end C94.Cert
