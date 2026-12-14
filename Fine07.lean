module
public import FinePrice
public import C94.Part42
public import C94.Part43
public import C94.Part44
public import C94.Part45
public import C94.Part46
public import C94.Part47

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part42_fine : Part42.all Parcel.fine = true := by decide +kernel
theorem Part43_fine : Part43.all Parcel.fine = true := by decide +kernel
theorem Part44_fine : Part44.all Parcel.fine = true := by decide +kernel
theorem Part45_fine : Part45.all Parcel.fine = true := by decide +kernel
theorem Part46_fine : Part46.all Parcel.fine = true := by decide +kernel
theorem Part47_fine : Part47.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
