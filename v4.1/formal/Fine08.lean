import FinePrice
import C94.Part48
import C94.Part49
import C94.Part50
import C94.Part51
import C94.Part52
import C94.Part53
namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part48_fine : Part48.all Parcel.fine = true := by decide +kernel
theorem Part49_fine : Part49.all Parcel.fine = true := by decide +kernel
theorem Part50_fine : Part50.all Parcel.fine = true := by decide +kernel
theorem Part51_fine : Part51.all Parcel.fine = true := by decide +kernel
theorem Part52_fine : Part52.all Parcel.fine = true := by decide +kernel
theorem Part53_fine : Part53.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
