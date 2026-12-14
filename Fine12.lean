module
public import FinePrice
public import C94.Part72
public import C94.Part73
public import C94.Part74
public import C94.Part75
public import C94.Part76
public import C94.Part77

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part72_fine : Part72.all Parcel.fine = true := by decide +kernel
theorem Part73_fine : Part73.all Parcel.fine = true := by decide +kernel
theorem Part74_fine : Part74.all Parcel.fine = true := by decide +kernel
theorem Part75_fine : Part75.all Parcel.fine = true := by decide +kernel
theorem Part76_fine : Part76.all Parcel.fine = true := by decide +kernel
theorem Part77_fine : Part77.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
