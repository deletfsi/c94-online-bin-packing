module
public import FinePrice
public import C94.Part66
public import C94.Part67
public import C94.Part68
public import C94.Part69
public import C94.Part70
public import C94.Part71

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false
theorem Part66_fine : Part66.all Parcel.fine = true := by decide +kernel
theorem Part67_fine : Part67.all Parcel.fine = true := by decide +kernel
theorem Part68_fine : Part68.all Parcel.fine = true := by decide +kernel
theorem Part69_fine : Part69.all Parcel.fine = true := by decide +kernel
theorem Part70_fine : Part70.all Parcel.fine = true := by decide +kernel
theorem Part71_fine : Part71.all Parcel.fine = true := by decide +kernel
end C94.Temporal.Reduced
