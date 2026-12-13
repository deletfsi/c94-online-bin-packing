import FinePrice
import C94.Part18
import C94.Part19
import C94.Part20
import C94.Part21
import C94.Part22
import C94.Part23
namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part18_fine : Part18.all Parcel.fine = true := by decide +kernel
theorem Part19_fine : Part19.all Parcel.fine = true := by decide +kernel
theorem Part20_fine : Part20.all Parcel.fine = true := by decide +kernel
theorem Part21_fine : Part21.all Parcel.fine = true := by decide +kernel
theorem Part22_fine : Part22.all Parcel.fine = true := by decide +kernel
theorem Part23_fine : Part23.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
