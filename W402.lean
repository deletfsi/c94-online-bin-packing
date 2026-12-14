module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block402_0 : ((c402.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block402_10 : ((c402.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block402_20 : ((c402.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block402_30 : ((c402.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block402_40 : ((c402.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co402 : c402.all standardOK = true := by
  rw [show c402 = ((c402.drop 0).take 10) ++ ((c402.drop 10).take 10) ++ ((c402.drop 20).take 10) ++ ((c402.drop 30).take 10) ++ ((c402.drop 40).take 10) by rfl]
  simp only [List.all_append,block402_0,block402_10,block402_20,block402_30,block402_40,Bool.and_self]
end C94.Temporal.Speed
