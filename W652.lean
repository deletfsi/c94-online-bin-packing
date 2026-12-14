module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block652_0 : ((c652.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block652_10 : ((c652.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block652_20 : ((c652.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block652_30 : ((c652.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block652_40 : ((c652.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co652 : c652.all standardOK = true := by
  rw [show c652 = ((c652.drop 0).take 10) ++ ((c652.drop 10).take 10) ++ ((c652.drop 20).take 10) ++ ((c652.drop 30).take 10) ++ ((c652.drop 40).take 10) by rfl]
  simp only [List.all_append,block652_0,block652_10,block652_20,block652_30,block652_40,Bool.and_self]
end C94.Temporal.Speed
