module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block302_0 : ((c302.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block302_10 : ((c302.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block302_20 : ((c302.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block302_30 : ((c302.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block302_40 : ((c302.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co302 : c302.all standardOK = true := by
  rw [show c302 = ((c302.drop 0).take 10) ++ ((c302.drop 10).take 10) ++ ((c302.drop 20).take 10) ++ ((c302.drop 30).take 10) ++ ((c302.drop 40).take 10) by rfl]
  simp only [List.all_append,block302_0,block302_10,block302_20,block302_30,block302_40,Bool.and_self]
end C94.Temporal.Speed
