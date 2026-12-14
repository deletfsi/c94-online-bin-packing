module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block52_0 : ((c52.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block52_10 : ((c52.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block52_20 : ((c52.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block52_30 : ((c52.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block52_40 : ((c52.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co52 : c52.all standardOK = true := by
  rw [show c52 = ((c52.drop 0).take 10) ++ ((c52.drop 10).take 10) ++ ((c52.drop 20).take 10) ++ ((c52.drop 30).take 10) ++ ((c52.drop 40).take 10) by rfl]
  simp only [List.all_append,block52_0,block52_10,block52_20,block52_30,block52_40,Bool.and_self]
end C94.Temporal.Speed
