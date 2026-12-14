module
public import W2
public import W52
public import W102
public import W152
public import W202
public import W252
public import W302
public import W352
public import W402
public import W452
public import W502
public import W552
public import W602
public import W652
public import W702
public import W752
public import W802
public import W852
public import W902
public import W952
public import Prices

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem tinyOK : columnOK tinyChart = true := by decide +kernel
theorem streamOK : chart.all standardOK = true := by simp only [chart,List.all_append,co2,co52,co102,co152,co202,co252,co302,co352,co402,co452,co502,co552,co602,co652,co702,co752,co802,co852,co902,co952,Bool.and_self]
theorem orderOK : chart.map Column.j = List.range' 2 982 := by decide +kernel
end C94.Temporal.Speed
