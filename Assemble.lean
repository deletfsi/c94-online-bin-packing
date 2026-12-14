module
public import C94.FinalCheck
public import Pack0
public import Pack1
public import Pack2
public import Pack3
public import Pack4
public import Pack5
public import Pack6
public import Pack7
public import Pack8
public import Pack9
public import Pack10
public import Pack11
public import Pack12
public import Pack13
public import Pack14
public import Pack15
public import Pack16
public import Pack17
public import Pack18
public import Pack19

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 300000
set_option Elab.async false
def allSeries : List Pair := ((((((series0 ++ (series1 ++ series2)) ++ (series3 ++ (series4 ++ series5))) ++ ((series6 ++ (series7 ++ series8)) ++ (series9 ++ (series10 ++ series11)))) ++ (((series12 ++ (series13 ++ series14)) ++ (series15 ++ (series16 ++ series17))) ++ ((series18 ++ (series19 ++ series20)) ++ ((series21 ++ series22) ++ (series23 ++ series24))))) ++ ((((series25 ++ (series26 ++ series27)) ++ (series28 ++ (series29 ++ series30))) ++ ((series31 ++ (series32 ++ series33)) ++ (series34 ++ (series35 ++ series36)))) ++ (((series37 ++ (series38 ++ series39)) ++ (series40 ++ (series41 ++ series42))) ++ ((series43 ++ (series44 ++ series45)) ++ ((series46 ++ series47) ++ (series48 ++ series49)))))) ++ (((((series50 ++ (series51 ++ series52)) ++ (series53 ++ (series54 ++ series55))) ++ ((series56 ++ (series57 ++ series58)) ++ (series59 ++ (series60 ++ series61)))) ++ (((series62 ++ (series63 ++ series64)) ++ (series65 ++ (series66 ++ series67))) ++ ((series68 ++ (series69 ++ series70)) ++ ((series71 ++ series72) ++ (series73 ++ series74))))) ++ ((((series75 ++ (series76 ++ series77)) ++ (series78 ++ (series79 ++ series80))) ++ ((series81 ++ (series82 ++ series83)) ++ (series84 ++ (series85 ++ series86)))) ++ (((series87 ++ (series88 ++ series89)) ++ (series90 ++ (series91 ++ series92))) ++ ((series93 ++ (series94 ++ series95)) ++ ((series96 ++ series97) ++ (series98 ++ series99)))))))
theorem fullyChecked : Checked allSeries := (joinChecked (joinChecked (joinChecked (joinChecked (joinChecked (joinChecked g0 (joinChecked g1 g2)) (joinChecked g3 (joinChecked g4 g5))) (joinChecked (joinChecked g6 (joinChecked g7 g8)) (joinChecked g9 (joinChecked g10 g11)))) (joinChecked (joinChecked (joinChecked g12 (joinChecked g13 g14)) (joinChecked g15 (joinChecked g16 g17))) (joinChecked (joinChecked g18 (joinChecked g19 g20)) (joinChecked (joinChecked g21 g22) (joinChecked g23 g24))))) (joinChecked (joinChecked (joinChecked (joinChecked g25 (joinChecked g26 g27)) (joinChecked g28 (joinChecked g29 g30))) (joinChecked (joinChecked g31 (joinChecked g32 g33)) (joinChecked g34 (joinChecked g35 g36)))) (joinChecked (joinChecked (joinChecked g37 (joinChecked g38 g39)) (joinChecked g40 (joinChecked g41 g42))) (joinChecked (joinChecked g43 (joinChecked g44 g45)) (joinChecked (joinChecked g46 g47) (joinChecked g48 g49)))))) (joinChecked (joinChecked (joinChecked (joinChecked (joinChecked g50 (joinChecked g51 g52)) (joinChecked g53 (joinChecked g54 g55))) (joinChecked (joinChecked g56 (joinChecked g57 g58)) (joinChecked g59 (joinChecked g60 g61)))) (joinChecked (joinChecked (joinChecked g62 (joinChecked g63 g64)) (joinChecked g65 (joinChecked g66 g67))) (joinChecked (joinChecked g68 (joinChecked g69 g70)) (joinChecked (joinChecked g71 g72) (joinChecked g73 g74))))) (joinChecked (joinChecked (joinChecked (joinChecked g75 (joinChecked g76 g77)) (joinChecked g78 (joinChecked g79 g80))) (joinChecked (joinChecked g81 (joinChecked g82 g83)) (joinChecked g84 (joinChecked g85 g86)))) (joinChecked (joinChecked (joinChecked g87 (joinChecked g88 g89)) (joinChecked g90 (joinChecked g91 g92))) (joinChecked (joinChecked g93 (joinChecked g94 g95)) (joinChecked (joinChecked g96 g97) (joinChecked g98 g99)))))))
theorem rmap : allSeries.map Prod.fst = records.flat := by rfl
def grouped : List Parcel := ((((((Part00 ++ Part01) ++ (Part02 ++ Part03)) ++ ((Part04 ++ Part05) ++ (Part06 ++ (Part07 ++ Part08)))) ++ (((Part09 ++ Part10) ++ (Part11 ++ (Part12 ++ Part13))) ++ ((Part14 ++ Part15) ++ (Part16 ++ (Part17 ++ Part18))))) ++ ((((Part19 ++ Part20) ++ (Part21 ++ (Part22 ++ Part23))) ++ ((Part24 ++ Part25) ++ (Part26 ++ (Part27 ++ Part28)))) ++ (((Part29 ++ Part30) ++ (Part31 ++ (Part32 ++ Part33))) ++ ((Part34 ++ Part35) ++ (Part36 ++ (Part37 ++ Part38)))))) ++ (((((Part39 ++ Part40) ++ (Part41 ++ Part42)) ++ ((Part43 ++ Part44) ++ (Part45 ++ (Part46 ++ Part47)))) ++ (((Part48 ++ Part49) ++ (Part50 ++ (Part51 ++ Part52))) ++ ((Part53 ++ Part54) ++ (Part55 ++ (Part56 ++ Part57))))) ++ ((((Part58 ++ Part59) ++ (Part60 ++ (Part61 ++ Part62))) ++ ((Part63 ++ Part64) ++ (Part65 ++ (Part66 ++ Part67)))) ++ (((Part68 ++ Part69) ++ (Part70 ++ (Part71 ++ Part72))) ++ ((Part73 ++ Part74) ++ (Part75 ++ (Part76 ++ Part77)))))))
theorem bmap : allSeries.map Prod.snd = packets := by
  have hg : grouped = packets := by simp only [grouped,packets,List.append_assoc]
  rw [←hg]
  rfl
end C94.Temporal.Speed
