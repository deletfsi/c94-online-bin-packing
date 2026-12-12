-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem r2999_u_h9 : checkSplitHint r2999TailU (53, 360, 111082191463590) = true := by decide +kernel

theorem r2999_u_h10 : checkSplitHint r2999TailU (7, 48, 111054747761798) = true := by decide +kernel

theorem r2999_u_h11 : checkSplitHint r2999TailU (1, 14, 86170169249133) = true := by decide +kernel


end C94.Cert
