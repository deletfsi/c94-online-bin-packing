module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block852_0 : ((c852.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block852_10 : ((c852.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block852_20 : ((c852.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block852_30 : ((c852.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block852_40 : ((c852.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co852 : c852.all standardOK = true := by
  rw [show c852 = ((c852.drop 0).take 10) ++ ((c852.drop 10).take 10) ++ ((c852.drop 20).take 10) ++ ((c852.drop 30).take 10) ++ ((c852.drop 40).take 10) by rfl]
  simp only [List.all_append,block852_0,block852_10,block852_20,block852_30,block852_40,Bool.and_self]
end C94.Temporal.Speed
