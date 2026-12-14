module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block702_0 : ((c702.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block702_10 : ((c702.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block702_20 : ((c702.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block702_30 : ((c702.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block702_40 : ((c702.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co702 : c702.all standardOK = true := by
  rw [show c702 = ((c702.drop 0).take 10) ++ ((c702.drop 10).take 10) ++ ((c702.drop 20).take 10) ++ ((c702.drop 30).take 10) ++ ((c702.drop 40).take 10) by rfl]
  simp only [List.all_append,block702_0,block702_10,block702_20,block702_30,block702_40,Bool.and_self]
end C94.Temporal.Speed
