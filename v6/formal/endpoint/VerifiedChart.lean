import W2
import W52
import W102
import W152
import W202
import W252
import W302
import W352
import W402
import W452
import W502
import W552
import W602
import W652
import W702
import W752
import W802
import W852
import W902
import W952
import Prices
namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
theorem tinyOK : columnOK tinyChart = true := by decide +kernel
theorem streamOK : chart.all standardOK = true := by simp only [chart,List.all_append,co2,co52,co102,co152,co202,co252,co302,co352,co402,co452,co502,co552,co602,co652,co702,co752,co802,co852,co902,co952,Bool.and_self]
theorem orderOK : chart.map Column.j = List.range' 2 982 := by decide +kernel
end C94.Temporal.Speed
