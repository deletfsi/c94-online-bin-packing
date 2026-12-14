module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block502_0 : ((c502.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block502_10 : ((c502.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block502_20 : ((c502.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block502_30 : ((c502.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block502_40 : ((c502.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co502 : c502.all standardOK = true := by
  rw [show c502 = ((c502.drop 0).take 10) ++ ((c502.drop 10).take 10) ++ ((c502.drop 20).take 10) ++ ((c502.drop 30).take 10) ++ ((c502.drop 40).take 10) by rfl]
  simp only [List.all_append,block502_0,block502_10,block502_20,block502_30,block502_40,Bool.and_self]
end C94.Temporal.Speed
