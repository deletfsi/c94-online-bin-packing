module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block452_0 : ((c452.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block452_10 : ((c452.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block452_20 : ((c452.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block452_30 : ((c452.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block452_40 : ((c452.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co452 : c452.all standardOK = true := by
  rw [show c452 = ((c452.drop 0).take 10) ++ ((c452.drop 10).take 10) ++ ((c452.drop 20).take 10) ++ ((c452.drop 30).take 10) ++ ((c452.drop 40).take 10) by rfl]
  simp only [List.all_append,block452_0,block452_10,block452_20,block452_30,block452_40,Bool.and_self]
end C94.Temporal.Speed
