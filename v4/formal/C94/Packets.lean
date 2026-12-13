import C94.Part00
import C94.Part01
import C94.Part02
import C94.Part03
import C94.Part04
import C94.Part05
import C94.Part06
import C94.Part07
import C94.Part08
import C94.Part09
import C94.Part10
import C94.Part11
import C94.Part12
import C94.Part13
import C94.Part14
import C94.Part15
import C94.Part16
import C94.Part17
import C94.Part18
import C94.Part19
import C94.Part20
import C94.Part21
import C94.Part22
import C94.Part23
import C94.Part24
import C94.Part25
import C94.Part26
import C94.Part27
import C94.Part28
import C94.Part29
import C94.Part30
import C94.Part31
import C94.Part32
import C94.Part33
import C94.Part34
import C94.Part35
import C94.Part36
import C94.Part37
import C94.Part38
import C94.Part39
import C94.Part40
import C94.Part41
import C94.Part42
import C94.Part43
import C94.Part44
import C94.Part45
import C94.Part46
import C94.Part47
import C94.Part48
import C94.Part49
import C94.Part50
import C94.Part51
import C94.Part52
import C94.Part53
import C94.Part54
import C94.Part55
import C94.Part56
import C94.Part57
import C94.Part58
import C94.Part59
import C94.Part60
import C94.Part61
import C94.Part62
import C94.Part63
import C94.Part64
import C94.Part65
import C94.Part66
import C94.Part67
import C94.Part68
import C94.Part69
import C94.Part70
import C94.Part71
import C94.Part72
import C94.Part73
import C94.Part74
import C94.Part75
import C94.Part76
import C94.Part77

namespace C94.Temporal.Reduced
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def packets : List Parcel := Part00 ++ Part01 ++ Part02 ++ Part03 ++ Part04 ++ Part05 ++ Part06 ++ Part07 ++ Part08 ++ Part09 ++ Part10 ++ Part11 ++ Part12 ++ Part13 ++ Part14 ++ Part15 ++ Part16 ++ Part17 ++ Part18 ++ Part19 ++ Part20 ++ Part21 ++ Part22 ++ Part23 ++ Part24 ++ Part25 ++ Part26 ++ Part27 ++ Part28 ++ Part29 ++ Part30 ++ Part31 ++ Part32 ++ Part33 ++ Part34 ++ Part35 ++ Part36 ++ Part37 ++ Part38 ++ Part39 ++ Part40 ++ Part41 ++ Part42 ++ Part43 ++ Part44 ++ Part45 ++ Part46 ++ Part47 ++ Part48 ++ Part49 ++ Part50 ++ Part51 ++ Part52 ++ Part53 ++ Part54 ++ Part55 ++ Part56 ++ Part57 ++ Part58 ++ Part59 ++ Part60 ++ Part61 ++ Part62 ++ Part63 ++ Part64 ++ Part65 ++ Part66 ++ Part67 ++ Part68 ++ Part69 ++ Part70 ++ Part71 ++ Part72 ++ Part73 ++ Part74 ++ Part75 ++ Part76 ++ Part77
theorem all_passed : packets.all Parcel.ok = true := by
  simp only [packets,List.all_append,
    Part00_ok, Part01_ok, Part02_ok, Part03_ok, Part04_ok, Part05_ok, Part06_ok, Part07_ok, Part08_ok, Part09_ok, Part10_ok, Part11_ok, Part12_ok, Part13_ok, Part14_ok, Part15_ok, Part16_ok, Part17_ok, Part18_ok, Part19_ok, Part20_ok, Part21_ok, Part22_ok, Part23_ok, Part24_ok, Part25_ok, Part26_ok, Part27_ok, Part28_ok, Part29_ok, Part30_ok, Part31_ok, Part32_ok, Part33_ok, Part34_ok, Part35_ok, Part36_ok, Part37_ok, Part38_ok, Part39_ok, Part40_ok, Part41_ok, Part42_ok, Part43_ok, Part44_ok, Part45_ok, Part46_ok, Part47_ok, Part48_ok, Part49_ok, Part50_ok, Part51_ok, Part52_ok, Part53_ok, Part54_ok, Part55_ok, Part56_ok, Part57_ok, Part58_ok, Part59_ok, Part60_ok, Part61_ok, Part62_ok, Part63_ok, Part64_ok, Part65_ok, Part66_ok, Part67_ok, Part68_ok, Part69_ok, Part70_ok, Part71_ok, Part72_ok, Part73_ok, Part74_ok, Part75_ok, Part76_ok, Part77_ok, Bool.and_true]
theorem packets_size : packets.length = 3000 := by decide +kernel
end C94.Temporal.Reduced
