module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block352_0 : ((c352.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block352_10 : ((c352.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block352_20 : ((c352.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block352_30 : ((c352.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block352_40 : ((c352.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co352 : c352.all standardOK = true := by
  rw [show c352 = ((c352.drop 0).take 10) ++ ((c352.drop 10).take 10) ++ ((c352.drop 20).take 10) ++ ((c352.drop 30).take 10) ++ ((c352.drop 40).take 10) by rfl]
  simp only [List.all_append,block352_0,block352_10,block352_20,block352_30,block352_40,Bool.and_self]
end C94.Temporal.Speed
