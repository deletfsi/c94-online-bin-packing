module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block902_0 : ((c902.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block902_10 : ((c902.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block902_20 : ((c902.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block902_30 : ((c902.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block902_40 : ((c902.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co902 : c902.all standardOK = true := by
  rw [show c902 = ((c902.drop 0).take 10) ++ ((c902.drop 10).take 10) ++ ((c902.drop 20).take 10) ++ ((c902.drop 30).take 10) ++ ((c902.drop 40).take 10) by rfl]
  simp only [List.all_append,block902_0,block902_10,block902_20,block902_30,block902_40,Bool.and_self]
end C94.Temporal.Speed
