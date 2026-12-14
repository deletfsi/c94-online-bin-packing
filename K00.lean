module
public import Chart

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def r0 : Record := ⟨(0,0),(1,2159),(0,0),(0,0),(1593251519,9999999999),(1,0),0,2,false⟩
def b0 : Parcel := ⟨(1,2159),⟨1569206000001000000,[]⟩,⟨1229484960002160000000,[]⟩⟩
theorem h0 : chart.all (low r0 b0) = true := by decide +kernel
def r1 : Record := ⟨(1,2159),(1,1139),(0,0),(0,0),(1593251519,9999999999),(1,0),0,2,false⟩
def b1 : Parcel := ⟨(1,1139),⟨1569206000001000000,[]⟩,⟨648894840001140000000,[]⟩⟩
theorem h1 : chart.all (low r1 b1) = true := by decide +kernel
def r2 : Record := ⟨(1,1139),(1,959),(0,0),(0,0),(1593251519,9999999999),(1,0),0,2,false⟩
def b2 : Parcel := ⟨(1,959),⟨1569206000001000000,[]⟩,⟨546437760000960000000,[]⟩⟩
theorem h2 : chart.all (low r2 b2) = true := by decide +kernel
def r3 : Record := ⟨(1,959),(1,799),(0,0),(0,0),(1593251519,9999999999),(1,0),0,2,false⟩
def b3 : Parcel := ⟨(1,799),⟨1569206000001000000,[]⟩,⟨455364800000800000000,[]⟩⟩
theorem h3 : chart.all (low r3 b3) = true := by decide +kernel
def r4 : Record := ⟨(1,799),(1,629),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b4 : Parcel := ⟨(1,629),⟨1569206000001000000,[]⟩,⟨358599780000630000000,[]⟩⟩
theorem h4 : chart.all (low r4 b4) = true := by decide +kernel
def r5 : Record := ⟨(1,629),(1,527),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b5 : Parcel := ⟨(1,527),⟨1569206000001000000,[]⟩,⟨300540768000528000000,[]⟩⟩
theorem h5 : chart.all (low r5 b5) = true := by decide +kernel
def r6 : Record := ⟨(1,527),(1,459),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b6 : Parcel := ⟨(1,459),⟨1569206000001000000,[]⟩,⟨261834760000460000000,[]⟩⟩
theorem h6 : chart.all (low r6 b6) = true := by decide +kernel
def r7 : Record := ⟨(1,459),(1,374),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b7 : Parcel := ⟨(1,374),⟨1569206000001000000,[]⟩,⟨213452250000375000000,[]⟩⟩
theorem h7 : chart.all (low r7 b7) = true := by decide +kernel
def r8 : Record := ⟨(1,374),(1,359),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b8 : Parcel := ⟨(1,359),⟨1569206000001000000,[]⟩,⟨204914160000360000000,[]⟩⟩
theorem h8 : chart.all (low r8 b8) = true := by decide +kernel
def r9 : Record := ⟨(1,359),(1,323),(0,0),(0,0),(1593251519,9999999999),(1,0),0,3,false⟩
def b9 : Parcel := ⟨(1,323),⟨1569206000001000000,[]⟩,⟨184422744000324000000,[]⟩⟩
theorem h9 : chart.all (low r9 b9) = true := by decide +kernel
def r10 : Record := ⟨(1,323),(1,319),(0,0),(0,0),(1593251519,9999999999),(1,0),0,3,false⟩
def b10 : Parcel := ⟨(1,319),⟨1569206000001000000,[]⟩,⟨182145920000320000000,[]⟩⟩
theorem h10 : chart.all (low r10 b10) = true := by decide +kernel
def r11 : Record := ⟨(1,319),(1,289),(0,0),(0,0),(1593251519,9999999999),(1,0),0,3,false⟩
def b11 : Parcel := ⟨(1,289),⟨1569206000001000000,[]⟩,⟨165069740000290000000,[]⟩⟩
theorem h11 : chart.all (low r11 b11) = true := by decide +kernel
def r12 : Record := ⟨(1,289),(7,1859),(0,0),(0,0),(1593251519,9999999999),(1,0),0,3,false⟩
def b12 : Parcel := ⟨(7,1859),⟨1569206000001000000,[]⟩,⟨151246165714551428571,[]⟩⟩
theorem h12 : chart.all (low r12 b12) = true := by decide +kernel
def r13 : Record := ⟨(7,1859),(2,494),(0,0),(0,0),(1593251519,9999999999),(1,0),0,3,false⟩
def b13 : Parcel := ⟨(2,494),⟨1569206000001000000,[]⟩,⟨140878485000247500000,[]⟩⟩
theorem h13 : chart.all (low r13 b13) = true := by decide +kernel
def r14 : Record := ⟨(2,494),(1,239),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b14 : Parcel := ⟨(1,239),⟨1569206000001000000,[]⟩,⟨136609440000240000000,[]⟩⟩
theorem h14 : chart.all (low r14 b14) = true := by decide +kernel
def r15 : Record := ⟨(1,239),(1,238),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b15 : Parcel := ⟨(1,238),⟨1569206000001000000,[]⟩,⟨136040234000239000000,[]⟩⟩
theorem h15 : chart.all (low r15 b15) = true := by decide +kernel
def r16 : Record := ⟨(1,238),(1,237),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b16 : Parcel := ⟨(1,237),⟨1569206000001000000,[]⟩,⟨135471028000238000000,[]⟩⟩
theorem h16 : chart.all (low r16 b16) = true := by decide +kernel
def r17 : Record := ⟨(1,237),(1,236),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b17 : Parcel := ⟨(1,236),⟨1569206000001000000,[]⟩,⟨134901822000237000000,[]⟩⟩
theorem h17 : chart.all (low r17 b17) = true := by decide +kernel
def r18 : Record := ⟨(1,236),(1,235),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b18 : Parcel := ⟨(1,235),⟨1569206000001000000,[]⟩,⟨134332616000236000000,[]⟩⟩
theorem h18 : chart.all (low r18 b18) = true := by decide +kernel
def r19 : Record := ⟨(1,235),(1,234),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b19 : Parcel := ⟨(1,234),⟨1569206000001000000,[]⟩,⟨133763410000235000000,[]⟩⟩
theorem h19 : chart.all (low r19 b19) = true := by decide +kernel
def r20 : Record := ⟨(1,234),(1,233),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b20 : Parcel := ⟨(1,233),⟨1569206000001000000,[]⟩,⟨133194204000234000000,[]⟩⟩
theorem h20 : chart.all (low r20 b20) = true := by decide +kernel
def r21 : Record := ⟨(1,233),(3,699),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b21 : Parcel := ⟨(3,699),⟨1569206000001000000,[]⟩,⟨132814733333566666666,[]⟩⟩
theorem h21 : chart.all (low r21 b21) = true := by decide +kernel
def r22 : Record := ⟨(3,699),(1,232),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b22 : Parcel := ⟨(1,232),⟨1569206000001000000,[]⟩,⟨132624998000233000000,[]⟩⟩
theorem h22 : chart.all (low r22 b22) = true := by decide +kernel
def r23 : Record := ⟨(1,232),(1,231),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b23 : Parcel := ⟨(1,231),⟨1569206000001000000,[]⟩,⟨132055792000232000000,[]⟩⟩
theorem h23 : chart.all (low r23 b23) = true := by decide +kernel
def r24 : Record := ⟨(1,231),(1,230),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b24 : Parcel := ⟨(1,230),⟨1569206000001000000,[]⟩,⟨131486586000231000000,[]⟩⟩
theorem h24 : chart.all (low r24 b24) = true := by decide +kernel
def r25 : Record := ⟨(1,230),(1,229),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b25 : Parcel := ⟨(1,229),⟨1569206000001000000,[]⟩,⟨130917380000230000000,[]⟩⟩
theorem h25 : chart.all (low r25 b25) = true := by decide +kernel
def r26 : Record := ⟨(1,229),(1,228),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b26 : Parcel := ⟨(1,228),⟨1569206000001000000,[]⟩,⟨130348174000229000000,[]⟩⟩
theorem h26 : chart.all (low r26 b26) = true := by decide +kernel
def r27 : Record := ⟨(1,228),(1,227),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b27 : Parcel := ⟨(1,227),⟨1569206000001000000,[]⟩,⟨129778968000228000000,[]⟩⟩
theorem h27 : chart.all (low r27 b27) = true := by decide +kernel
def r28 : Record := ⟨(1,227),(1,226),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b28 : Parcel := ⟨(1,226),⟨1569206000001000000,[]⟩,⟨129209762000227000000,[]⟩⟩
theorem h28 : chart.all (low r28 b28) = true := by decide +kernel
def r29 : Record := ⟨(1,226),(1,225),(0,0),(0,0),(1593251519,9999999999),(1,0),0,0,false⟩
def b29 : Parcel := ⟨(1,225),⟨1569206000001000000,[]⟩,⟨128640556000226000000,[]⟩⟩
theorem h29 : chart.all (low r29 b29) = true := by decide +kernel
end C94.Temporal.Speed
