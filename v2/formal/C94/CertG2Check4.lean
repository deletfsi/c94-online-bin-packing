-- Modified for the 3,000-row C94 v2 certificate. Adapted from Will Kirschenman (Apache-2.0).
module

public import C94.CertG2Part4_0
public import C94.CertG2Part4_1
public import C94.CertG2Part4_2
public import C94.CertG2Part4_3
public import C94.CertG2Part4_4
public import C94.CertG2Part4_5
public import C94.CertG2Last0
public import C94.CertG2Last1
public import C94.CertG2Last2
public import C94.CertG2Last3
public import C94.CertG2Last4
public import C94.CertG2Last5

@[expose] public section
namespace C94.Cert

set_option maxRecDepth 200000
set_option Elab.async false

theorem r2999_g_h0 : checkSplitHint r2999TailG (1, 6, 112103442529441) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h1

theorem r2999_g_h1 : checkSplitHint r2999TailG (13, 80, 112082926090006) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h2

theorem r2999_g_h2 : checkSplitHint r2999TailG (383, 2400, 111755152034200) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h3

theorem r2999_g_h3 : checkSplitHint r2999TailG (51, 320, 111754586528789) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h4

theorem r2999_g_h4 : checkSplitHint r2999TailG (5, 32, 111746131582054) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h5

theorem r2999_g_h5 : checkSplitHint r2999TailG (743, 4800, 111577447815143) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h6

theorem r2999_g_h6 : checkSplitHint r2999TailG (3, 20, 111400628089779) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h7

theorem r2999_g_h7 : checkSplitHint r2999TailG (107, 720, 111169397529246) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h8

theorem r2999_g_h8 : checkSplitHint r2999TailG (53, 360, 111082191463590) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h9

theorem r2999_g_h9 : checkSplitHint r2999TailG (7, 48, 111054747761798) = true :=
  checkSplitHint_of_filt_eq rfl (by decide +kernel) r2999_u_h10

theorem r2999_g_h10 : checkSplitHint r2999TailG (1, 12, 56037561468166) = true := by decide +kernel

theorem r2999_g_h11 : checkSplitHint r2999TailG (1, 20, 9795100501583) = true := by decide +kernel

theorem r2999_g_h12 : checkSplitHint r2999TailG (1, 25, 5220892889260) = true := by decide +kernel

theorem r2999_u_all : r2999HintsU.all (checkSplitHint r2999TailU) = true := by
  unfold r2999HintsU
  simp only [List.all_cons, List.all_nil, Bool.and_true, r2999_u_h0, r2999_u_h1, r2999_u_h2, r2999_u_h3, r2999_u_h4, r2999_u_h5, r2999_u_h6, r2999_u_h7, r2999_u_h8, r2999_u_h9, r2999_u_h10, r2999_u_h11]

theorem r2999_g_all : r2999HintsG.all (checkSplitHint r2999TailG) = true := by
  unfold r2999HintsG
  simp only [List.all_cons, List.all_nil, Bool.and_true, r2999_g_h0, r2999_g_h1, r2999_g_h2, r2999_g_h3, r2999_g_h4, r2999_g_h5, r2999_g_h6, r2999_g_h7, r2999_g_h8, r2999_g_h9, r2999_g_h10, r2999_g_h11, r2999_g_h12]

theorem row2999_ok : checkG2ChunkFast cp4_last chkPt5 = true :=
  checkG2ChunkFast_of_splitParts cp4_last chkPt5 r2999_base_ok
    (eq_of_beq r2999_split_data_ok) r2999_u_all r2999_g_all


end C94.Cert
