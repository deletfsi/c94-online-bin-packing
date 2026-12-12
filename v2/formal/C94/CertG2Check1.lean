-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Part1_0
public import C94.CertG2Part1_1
public import C94.CertG2Part1_2
public import C94.CertG2Part1_3
public import C94.CertG2Part1_4

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false


end C94.Cert
