module
-- WU, v4.1. Endpoints with no certificate premise.
public import Finish
public import Result41
public import Lower41

@[expose] public section

namespace C94.Temporal.Refinement
open C94.Cert
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem global_result : Statement41 := combine C94.Temporal.Speed.coverage_proved

theorem additive (I : List Item) :
    (c94.cost I : ℝ) ≤ (1569455043497823049:ℝ) / 1000000000000000000 * OPT I + 8778 :=
  global_result.2.2.1 I

theorem endpoint :
    Constant94a.C94 ≤ (((1569455043497823049:ℝ)/1000000000000000000:ℝ):EReal) :=
  global_result.2.2.2.2

/-- Both inequalities refer to the ONE fixed v4 algorithm. -/
theorem interval :
    (((1569453308546379342:ℝ)/1000000000000000000:ℝ):EReal) < c94.asymptoticRatio ∧
    c94.asymptoticRatio ≤ (((1569455043497823049:ℝ)/1000000000000000000:ℝ):EReal) :=
  ⟨C94.Obstruction.strict_lower,global_result.2.2.2.1⟩

end C94.Temporal.Refinement
