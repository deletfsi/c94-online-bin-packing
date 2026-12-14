module
public import FinePrice
public import C94.Part54
public import C94.Part55
public import C94.Part56
public import C94.Part57
public import C94.Part58
public import C94.Part59

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part54_fine : Part54.all Parcel.fine = true := by decide +kernel
theorem Part55_fine : Part55.all Parcel.fine = true := by decide +kernel
theorem Part56_fine : Part56.all Parcel.fine = true := by decide +kernel
theorem Part57_fine : Part57.all Parcel.fine = true := by decide +kernel
theorem Part58_fine : Part58.all Parcel.fine = true := by decide +kernel
theorem Part59_fine : Part59.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
