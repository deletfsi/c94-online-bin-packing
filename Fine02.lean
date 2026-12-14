module
public import FinePrice
public import C94.Part12
public import C94.Part13
public import C94.Part14
public import C94.Part15
public import C94.Part16
public import C94.Part17

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part12_fine : Part12.all Parcel.fine = true := by decide +kernel
theorem Part13_fine : Part13.all Parcel.fine = true := by decide +kernel
theorem Part14_fine : Part14.all Parcel.fine = true := by decide +kernel
theorem Part15_fine : Part15.all Parcel.fine = true := by decide +kernel
theorem Part16_fine : Part16.all Parcel.fine = true := by decide +kernel
theorem Part17_fine : Part17.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
