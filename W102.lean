module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block102_0 : ((c102.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block102_10 : ((c102.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block102_20 : ((c102.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block102_30 : ((c102.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block102_40 : ((c102.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co102 : c102.all standardOK = true := by
  rw [show c102 = ((c102.drop 0).take 10) ++ ((c102.drop 10).take 10) ++ ((c102.drop 20).take 10) ++ ((c102.drop 30).take 10) ++ ((c102.drop 40).take 10) by rfl]
  simp only [List.all_append,block102_0,block102_10,block102_20,block102_30,block102_40,Bool.and_self]
end C94.Temporal.Speed
