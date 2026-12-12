import C94.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- This is a conditional statement about five reduced pricing inequalities.
   It is separate from the all-input upper bound. obstruction.py derives
   conservative rational coefficients from the four indicated v2 classes. -/

namespace C94Obstruction

/-- With v2 aggregates for classes 511, 612, 719 and 853, even the relaxed
    two-row pricing constraints are incompatible at 1.57002. -/
theorem reduced_system_infeasible (d u v w : ℝ)
    (hd : 0 ≤ d)
    (gapThird : u ≤ 57002 / 100000)
    (pair : 1 ≤ d * u + v)
    (gapHalf : d ≤ (57002 / 100000 - 1439292846 / 10000000000) * (1 + d))
    (wholeA : 2 * v + 5233568244 / 10000000000 - 1360035224 / 10000000000 * w
        ≤ 157002 / 100000)
    (wholeB : v + 2600940672 / 10000000000 + 9325905907 / 10000000000 * w
        ≤ 157002 / 100000) : False := by
  have hdu := mul_le_mul_of_nonneg_left gapThird hd
  have left : 7862 / 10000 < w := by linarith only [hdu, pair, gapHalf, wholeA]
  have right : w < 7862 / 10000 := by linarith only [hdu, pair, gapHalf, wholeB]
  exact (lt_irrefl w) (lt_trans right left)

#print axioms reduced_system_infeasible
end C94Obstruction
