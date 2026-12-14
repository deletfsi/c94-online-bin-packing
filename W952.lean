module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block952_0 : ((c952.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block952_10 : ((c952.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block952_20 : ((c952.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block952_30 : ((c952.drop 30).take 10).all standardOK = true := by decide +kernel
theorem co952 : c952.all standardOK = true := by
  rw [show c952 = ((c952.drop 0).take 10) ++ ((c952.drop 10).take 10) ++ ((c952.drop 20).take 10) ++ ((c952.drop 30).take 10) by rfl]
  simp only [List.all_append,block952_0,block952_10,block952_20,block952_30,Bool.and_self]
end C94.Temporal.Speed
