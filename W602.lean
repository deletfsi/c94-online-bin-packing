module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block602_0 : ((c602.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block602_10 : ((c602.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block602_20 : ((c602.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block602_30 : ((c602.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block602_40 : ((c602.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co602 : c602.all standardOK = true := by
  rw [show c602 = ((c602.drop 0).take 10) ++ ((c602.drop 10).take 10) ++ ((c602.drop 20).take 10) ++ ((c602.drop 30).take 10) ++ ((c602.drop 40).take 10) by rfl]
  simp only [List.all_append,block602_0,block602_10,block602_20,block602_30,block602_40,Bool.and_self]
end C94.Temporal.Speed
