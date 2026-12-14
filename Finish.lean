module
public import Certificate
public import Assemble

@[expose] public section

namespace C94.Temporal.Speed
open C94.Cert Num Reduced
set_option autoImplicit false
set_option maxHeartbeats 2400000
theorem coverage_proved : Coverage packets :=
  assemble fullyChecked rmap bmap streamOK orderOK tinyOK
theorem global_result : GlobalStatement := conclude coverage_proved
theorem additive (I : List Item) :
    (c94.cost I : ℝ) ≤ (1569455043498 : ℝ)/1000000000000 * OPT I + 12350 :=
  global_result.2.2.1 I
theorem asymptotic :
    c94.asymptoticRatio ≤ (((1569455043498:ℝ)/1000000000000 : ℝ) : EReal) :=
  global_result.2.2.2.1
theorem endpoint :
    Constant94a.C94 ≤ (((1569455043498:ℝ)/1000000000000 : ℝ) : EReal) :=
  global_result.2.2.2.2
end C94.Temporal.Speed
