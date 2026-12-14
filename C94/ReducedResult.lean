module
-- Rounding upward by less than 10^-12 permits compact integer certificates.
public import C94.Link
public import C94.Packets

@[expose] public section

namespace C94.Temporal.Reduced
open C94.Cert
theorem conditional_outward (hc : Coverage packets) :
    (∀ I, IsPacking I (c94.packing I)) ∧ c94.AdditiveBound R 12350 ∧
      Constant94a.C94 ≤ (R : EReal) := from_coverage all_passed hc
end C94.Temporal.Reduced
