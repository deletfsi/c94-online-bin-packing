module
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem block802_0 : ((c802.drop 0).take 10).all standardOK = true := by decide +kernel
theorem block802_10 : ((c802.drop 10).take 10).all standardOK = true := by decide +kernel
theorem block802_20 : ((c802.drop 20).take 10).all standardOK = true := by decide +kernel
theorem block802_30 : ((c802.drop 30).take 10).all standardOK = true := by decide +kernel
theorem block802_40 : ((c802.drop 40).take 10).all standardOK = true := by decide +kernel
theorem co802 : c802.all standardOK = true := by
  rw [show c802 = ((c802.drop 0).take 10) ++ ((c802.drop 10).take 10) ++ ((c802.drop 20).take 10) ++ ((c802.drop 30).take 10) ++ ((c802.drop 40).take 10) by rfl]
  simp only [List.all_append,block802_0,block802_10,block802_20,block802_30,block802_40,Bool.and_self]
end C94.Temporal.Speed
