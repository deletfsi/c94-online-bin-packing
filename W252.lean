module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block252_0 : ((c252.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block252_10 : ((c252.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block252_20 : ((c252.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block252_30 : ((c252.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block252_40 : ((c252.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co252 : c252.all standardOK = true := by
  rw [show c252 = ((c252.drop 0).take 10) ++ ((c252.drop 10).take 10) ++ ((c252.drop 20).take 10) ++ ((c252.drop 30).take 10) ++ ((c252.drop 40).take 10) by rfl]
  simp only [List.all_append,block252_0,block252_10,block252_20,block252_30,block252_40,Bool.and_self]
end C94.Temporal.Speed
