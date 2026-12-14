module
public import FinePrice
public import C94.Part06
public import C94.Part07
public import C94.Part08
public import C94.Part09
public import C94.Part10
public import C94.Part11

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part06_fine : Part06.all Parcel.fine = true := by decide +kernel
theorem Part07_fine : Part07.all Parcel.fine = true := by decide +kernel
theorem Part08_fine : Part08.all Parcel.fine = true := by decide +kernel
theorem Part09_fine : Part09.all Parcel.fine = true := by decide +kernel
theorem Part10_fine : Part10.all Parcel.fine = true := by decide +kernel
theorem Part11_fine : Part11.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
