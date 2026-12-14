module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block752_0 : ((c752.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block752_10 : ((c752.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block752_20 : ((c752.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block752_30 : ((c752.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block752_40 : ((c752.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co752 : c752.all standardOK = true := by
  rw [show c752 = ((c752.drop 0).take 10) ++ ((c752.drop 10).take 10) ++ ((c752.drop 20).take 10) ++ ((c752.drop 30).take 10) ++ ((c752.drop 40).take 10) by rfl]
  simp only [List.all_append,block752_0,block752_10,block752_20,block752_30,block752_40,Bool.and_self]
end C94.Temporal.Speed
