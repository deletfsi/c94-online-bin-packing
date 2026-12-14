module
public import C94.Rational

@[expose] public section

namespace C94.Temporal.Eval
set_option maxHeartbeats 0
set_option maxRecDepth 30000
theorem checkBands_passed : checkBands = true := by decide +kernel
theorem tinyB_cert : (tinyB:ℝ) ≤ C94.Cert.tbl.tinyB := min_fill checkBands_passed
end C94.Temporal.Eval
