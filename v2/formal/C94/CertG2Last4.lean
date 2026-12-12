-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Data4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem r2999_u_h5 : checkSplitHint r2999TailU (5, 32, 111746131582054) = true := by decide +kernel

theorem r2999_u_h6 : checkSplitHint r2999TailU (743, 4800, 111577447815143) = true := by decide +kernel

theorem r2999_u_h7 : checkSplitHint r2999TailU (3, 20, 111400628089779) = true := by decide +kernel

theorem r2999_u_h8 : checkSplitHint r2999TailU (107, 720, 111169397529246) = true := by decide +kernel


end C94.Cert
