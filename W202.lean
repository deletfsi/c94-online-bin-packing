module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block202_0 : ((c202.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block202_10 : ((c202.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block202_20 : ((c202.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block202_30 : ((c202.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block202_40 : ((c202.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co202 : c202.all standardOK = true := by
  rw [show c202 = ((c202.drop 0).take 10) ++ ((c202.drop 10).take 10) ++ ((c202.drop 20).take 10) ++ ((c202.drop 30).take 10) ++ ((c202.drop 40).take 10) by rfl]
  simp only [List.all_append,block202_0,block202_10,block202_20,block202_30,block202_40,Bool.and_self]
end C94.Temporal.Speed
