-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem r2999_u_h0 : checkSplitHint r2999TailU (1, 2, 952857578228421) = true := by decide +kernel


end C94.Cert
