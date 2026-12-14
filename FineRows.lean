module
public import C94.Packets
public import Fine00
public import Fine01
public import Fine02
public import Fine03
public import Fine04
public import Fine05
public import Fine06
public import Fine07
public import Fine08
public import Fine09
public import Fine10
public import Fine11
public import Fine12

@[expose] public section

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem all_fine : packets.all Parcel.fine = true := by
  simp only [packets,List.all_append,
    Part00_fine, Part01_fine, Part02_fine, Part03_fine, Part04_fine, Part05_fine,
    Part06_fine, Part07_fine, Part08_fine, Part09_fine, Part10_fine, Part11_fine,
    Part12_fine, Part13_fine, Part14_fine, Part15_fine, Part16_fine, Part17_fine,
    Part18_fine, Part19_fine, Part20_fine, Part21_fine, Part22_fine, Part23_fine,
    Part24_fine, Part25_fine, Part26_fine, Part27_fine, Part28_fine, Part29_fine,
    Part30_fine, Part31_fine, Part32_fine, Part33_fine, Part34_fine, Part35_fine,
    Part36_fine, Part37_fine, Part38_fine, Part39_fine, Part40_fine, Part41_fine,
    Part42_fine, Part43_fine, Part44_fine, Part45_fine, Part46_fine, Part47_fine,
    Part48_fine, Part49_fine, Part50_fine, Part51_fine, Part52_fine, Part53_fine,
    Part54_fine, Part55_fine, Part56_fine, Part57_fine, Part58_fine, Part59_fine,
    Part60_fine, Part61_fine, Part62_fine, Part63_fine, Part64_fine, Part65_fine,
    Part66_fine, Part67_fine, Part68_fine, Part69_fine, Part70_fine, Part71_fine,
    Part72_fine, Part73_fine, Part74_fine, Part75_fine, Part76_fine, Part77_fine, Bool.and_true]

end C94.Temporal.Reduced
