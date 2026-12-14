module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block152_0 : ((c152.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block152_10 : ((c152.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block152_20 : ((c152.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block152_30 : ((c152.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block152_40 : ((c152.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co152 : c152.all standardOK = true := by
  rw [show c152 = ((c152.drop 0).take 10) ++ ((c152.drop 10).take 10) ++ ((c152.drop 20).take 10) ++ ((c152.drop 30).take 10) ++ ((c152.drop 40).take 10) by rfl]
  simp only [List.all_append,block152_0,block152_10,block152_20,block152_30,block152_40,Bool.and_self]
end C94.Temporal.Speed
