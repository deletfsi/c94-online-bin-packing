-- Modified for the 3,000-row C94 v3 certificate. Adapted from Will Kirschenman (Apache-2.0).
/-
Copyright 2026 Will Kirschenman.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import C94

/-!
# Proved Solution (`Solution`)

Proves three bounds for the revised parameter table, from
`C94.Cert.c94_le_exact_proof`, `C94.Cert.c94_le_1570389800000_proof`, and
`C94.Cert.c94_additive_exact` in `C94/CertG2.lean`. The proof uses only Lean's standard
axioms (`propext`, `Quot.sound`, `Classical.choice`).
-/

@[expose] public section

namespace Constant94a

/-- Exact upper bound
`C94 ≤ 1570389800000 / 1000000000000`
(`≈ 1.570389800000`) on `Constant94a.C94`. -/
theorem c94_le_exact :
    C94 ≤ (((1570389800000 : ℝ) /
      1000000000000 : ℝ) : EReal) :=
  C94.Cert.c94_le_exact_proof

/-- Rounded upper bound `C94 ≤ 1.570389800000` on `Constant94a.C94`. -/
theorem c94_le_1570389800000 :
    C94 ≤ (((1570389800000 : ℝ) / 1000000000000 : ℝ) : EReal) :=
  C94.Cert.c94_le_1570389800000_proof

/-- Explicit online algorithm witness establishing `A(I) ≤ R_exact · OPT(I) + 8779` for all
finite inputs `I`. -/
theorem exists_alg_additive_exact :
    ∃ A : OnlineAlg, A.Feasible ∧
      A.AdditiveBound ((1570389800000 : ℝ) /
        1000000000000) 8779 :=
  ⟨C94.Cert.c94, C94.Cert.c94_feasible, C94.Cert.c94_additive_exact⟩

/-- Strict comparison with the exact rational in the 2026-12-08 Song table. -/
theorem c94_lt_song :
    C94 < (((3940555909359908545874643020431919428405255251993314022859901 : ℝ) /
      2509269177310415198169792613244698950153225105546797100000000 : ℝ) : EReal) := by
  refine lt_of_le_of_lt c94_le_exact ?_
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- Compare with the exact rational in the six-class certificate for PR 621. -/
theorem c94_lt_feng621 :
    C94 < (((38734681355801693058780937995657210652343 : ℝ) /
      24664244410200402831572701758750000000000 : ℝ) : EReal) := by
  refine lt_of_le_of_lt c94_le_exact ?_
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- Strict improvement over the exact rational bound from v1. -/
theorem c94_lt_v1 :
    C94 < (((215804999603163010344655795221312874335222354884581207573 : ℝ) /
      137420436989593456794982737720539207538000000000000000000 : ℝ) : EReal) := by
  refine lt_of_le_of_lt c94_le_exact ?_
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-- Strict improvement over the formal coefficient published in v2. -/
theorem c94_lt_v2 :
    C94 < (((1570394940000 : ℝ) / 1000000000000 : ℝ) : EReal) := by
  refine lt_of_le_of_lt c94_le_exact ?_
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

end Constant94a
