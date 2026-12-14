module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block2_0 : ((c2.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block2_10 : ((c2.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block2_20 : ((c2.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block2_30 : ((c2.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block2_40 : ((c2.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co2 : c2.all standardOK = true := by
  rw [show c2 = ((c2.drop 0).take 10) ++ ((c2.drop 10).take 10) ++ ((c2.drop 20).take 10) ++ ((c2.drop 30).take 10) ++ ((c2.drop 40).take 10) by rfl]
  simp only [List.all_append,block2_0,block2_10,block2_20,block2_30,block2_40,Bool.and_self]
end C94.Temporal.Speed
