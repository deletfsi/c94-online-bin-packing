module
public import FinePrice
public import C94.Part36
public import C94.Part37
public import C94.Part38
public import C94.Part39
public import C94.Part40
public import C94.Part41

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part36_fine : Part36.all Parcel.fine = true := by decide +kernel
theorem Part37_fine : Part37.all Parcel.fine = true := by decide +kernel
theorem Part38_fine : Part38.all Parcel.fine = true := by decide +kernel
theorem Part39_fine : Part39.all Parcel.fine = true := by decide +kernel
theorem Part40_fine : Part40.all Parcel.fine = true := by decide +kernel
theorem Part41_fine : Part41.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
