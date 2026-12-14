module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block552_0 : ((c552.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block552_10 : ((c552.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block552_20 : ((c552.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block552_30 : ((c552.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block552_40 : ((c552.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co552 : c552.all standardOK = true := by
  rw [show c552 = ((c552.drop 0).take 10) ++ ((c552.drop 10).take 10) ++ ((c552.drop 20).take 10) ++ ((c552.drop 30).take 10) ++ ((c552.drop 40).take 10) by rfl]
  simp only [List.all_append,block552_0,block552_10,block552_20,block552_30,block552_40,Bool.and_self]
end C94.Temporal.Speed
