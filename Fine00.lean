module
public import FinePrice
public import C94.Part00
public import C94.Part01
public import C94.Part02
public import C94.Part03
public import C94.Part04
public import C94.Part05

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part00_fine : Part00.all Parcel.fine = true := by decide +kernel
theorem Part01_fine : Part01.all Parcel.fine = true := by decide +kernel
theorem Part02_fine : Part02.all Parcel.fine = true := by decide +kernel
theorem Part03_fine : Part03.all Parcel.fine = true := by decide +kernel
theorem Part04_fine : Part04.all Parcel.fine = true := by decide +kernel
theorem Part05_fine : Part05.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
