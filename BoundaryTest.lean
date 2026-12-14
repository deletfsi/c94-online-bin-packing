module
-- WU, v4.1. A negative control for this compressed certificate only.
public import FinePrice
public import C94.Part36

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The residual-capacity inequality at local index 15 in Part36.
    This tests the same integer recursion at two consecutive numerators. -/
def residualTest (target : ℕ) : Bool :=
  match Part36[15]? with
  | none => false
  | some p =>
    let n := p.y.1
    let d := p.y.2 + 1
    let b := p.gap
    let base := b.density*n + scale*d
    Nat.ble base (target*d) &&
      bnbGoInt b.options n d ((target*d - base)/d)

theorem adjacent : residualTest num41 = true ∧ residualTest (num41 - 1) = false := by
  decide +kernel
end C94.Temporal.Reduced
