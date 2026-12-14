module
public import FinePrice
public import C94.Part24
public import C94.Part25
public import C94.Part26
public import C94.Part27
public import C94.Part28
public import C94.Part29

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part24_fine : Part24.all Parcel.fine = true := by decide +kernel
theorem Part25_fine : Part25.all Parcel.fine = true := by decide +kernel
theorem Part26_fine : Part26.all Parcel.fine = true := by decide +kernel
theorem Part27_fine : Part27.all Parcel.fine = true := by decide +kernel
theorem Part28_fine : Part28.all Parcel.fine = true := by decide +kernel
theorem Part29_fine : Part29.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
