module
public import FinePrice
public import C94.Part60
public import C94.Part61
public import C94.Part62
public import C94.Part63
public import C94.Part64
public import C94.Part65

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part60_fine : Part60.all Parcel.fine = true := by decide +kernel
theorem Part61_fine : Part61.all Parcel.fine = true := by decide +kernel
theorem Part62_fine : Part62.all Parcel.fine = true := by decide +kernel
theorem Part63_fine : Part63.all Parcel.fine = true := by decide +kernel
theorem Part64_fine : Part64.all Parcel.fine = true := by decide +kernel
theorem Part65_fine : Part65.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
