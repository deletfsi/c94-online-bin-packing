module
public import FinePrice
public import C94.Part30
public import C94.Part31
public import C94.Part32
public import C94.Part33
public import C94.Part34
public import C94.Part35

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part30_fine : Part30.all Parcel.fine = true := by decide +kernel
theorem Part31_fine : Part31.all Parcel.fine = true := by decide +kernel
theorem Part32_fine : Part32.all Parcel.fine = true := by decide +kernel
theorem Part33_fine : Part33.all Parcel.fine = true := by decide +kernel
theorem Part34_fine : Part34.all Parcel.fine = true := by decide +kernel
theorem Part35_fine : Part35.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
