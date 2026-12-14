module
public import Chart

@[expose] public section

namespace C94.Temporal.Speed
open Num Reduced
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def r600 : Record := ⟨(21,105),(22,110),(0,0),(0,0),(6489327,24999999),(1,0),0,77,false⟩
def b600 : Parcel := ⟨(22,110),⟨1569206000001000000,[]⟩,⟨2871903000005045454,[]⟩⟩
theorem h600 : chart.all (low r600 b600) = true := by decide +kernel
def r601 : Record := ⟨(22,110),(23,115),(0,0),(0,0),(6489327,24999999),(1,0),0,77,false⟩
def b601 : Parcel := ⟨(23,115),⟨1569206000001000000,[]⟩,⟨2870778086961565217,[]⟩⟩
theorem h601 : chart.all (low r601 b601) = true := by decide +kernel
def r602 : Record := ⟨(23,115),(119,599),(0,0),(0,0),(6489327,24999999),(1,0),0,77,false⟩
def b602 : Parcel := ⟨(119,599),⟨1569206000001000000,[]⟩,⟨2869946218492436974,[]⟩⟩
theorem h602 : chart.all (low r602 b602) = true := by decide +kernel
def r603 : Record := ⟨(119,599),(191,959),(0,0),(0,0),(6489327,24999999),(1,0),0,0,false⟩
def b603 : Parcel := ⟨(191,959),⟨1569206000001000000,[]⟩,⟨2860930680633298429,[]⟩⟩
theorem h603 : chart.all (low r603 b603) = true := by decide +kernel
def r604 : Record := ⟨(191,959),(1,4),(0,0),(0,0),(6489327,24999999),(1,0),0,0,false⟩
def b604 : Parcel := ⟨(1,4),⟨1569206000001000000,[]⟩,⟨2846030000005000000,[]⟩⟩
theorem h604 : chart.all (low r604 b604) = true := by decide +kernel
def r605 : Record := ⟨(1,4),(401,1999),(0,0),(0,0),(6489327,24999999),(1,0),0,78,false⟩
def b605 : Parcel := ⟨(401,1999),⟨1569206000001000000,[]⟩,⟨2838932668334164588,[]⟩⟩
theorem h605 : chart.all (low r605 b605) = true := by decide +kernel
def r606 : Record := ⟨(401,1999),(201,999),(0,0),(0,0),(6489327,24999999),(1,0),0,78,false⟩
def b606 : Parcel := ⟨(201,999),⟨1569206000001000000,[]⟩,⟨2831870646771144278,[]⟩⟩
theorem h606 : chart.all (low r606 b606) = true := by decide +kernel
def r607 : Record := ⟨(201,999),(9649,47999),(0,0),(0,0),(6489327,24999999),(1,0),0,78,false⟩
def b607 : Parcel := ⟨(9649,47999),⟨1569206000001000000,[]⟩,⟨2831577158259716032,[]⟩⟩
theorem h607 : chart.all (low r607 b607) = true := by decide +kernel
def r608 : Record := ⟨(9649,47999),(193,959),(0,0),(0,0),(6489327,24999999),(1,0),0,78,false⟩
def b608 : Parcel := ⟨(193,959),⟨1569206000001000000,[]⟩,⟨2831283730574922279,[]⟩⟩
theorem h608 : chart.all (low r608 b608) = true := by decide +kernel
def r609 : Record := ⟨(193,959),(129,639),(0,0),(0,0),(6489327,24999999),(1,0),0,0,false⟩
def b609 : Parcel := ⟨(129,639),⟨1569206000001000000,[]⟩,⟨2823967751942945736,[]⟩⟩
theorem h609 : chart.all (low r609 b609) = true := by decide +kernel
def r610 : Record := ⟨(129,639),(101,499),(0,0),(0,0),(6489327,24999999),(1,0),0,0,false⟩
def b610 : Parcel := ⟨(101,499),⟨1569206000001000000,[]⟩,⟨2817851485153465346,[]⟩⟩
theorem h610 : chart.all (low r610 b610) = true := by decide +kernel
def r611 : Record := ⟨(101,499),(97,479),(0,0),(0,0),(6489327,24999999),(1,0),0,0,false⟩
def b611 : Parcel := ⟨(97,479),⟨1569206000001000000,[]⟩,⟨2816689484541030927,[]⟩⟩
theorem h611 : chart.all (low r611 b611) = true := by decide +kernel
def r612 : Record := ⟨(97,479),(389,1919),(0,0),(0,0),(6489327,24999999),(1,0),0,0,false⟩
def b612 : Parcel := ⟨(389,1919),⟨1569206000001000000,[]⟩,⟨2809448637537069408,[]⟩⟩
theorem h612 : chart.all (low r612 b612) = true := by decide +kernel
def r613 : Record := ⟨(389,1919),(73,359),(0,0),(0,0),(6489327,24999999),(1,0),0,0,false⟩
def b613 : Parcel := ⟨(73,359),⟨1569206000001000000,[]⟩,⟨2807043287676164383,[]⟩⟩
theorem h613 : chart.all (low r613 b613) = true := by decide +kernel
def r614 : Record := ⟨(73,359),(203,999),(0,0),(0,0),(6489327,24999999),(1,0),0,79,false⟩
def b614 : Parcel := ⟨(203,999),⟨1569206000001000000,[]⟩,⟨2803970443354679802,[]⟩⟩
theorem h614 : chart.all (low r614 b614) = true := by decide +kernel
def r615 : Record := ⟨(203,999),(13,63),(0,0),(0,0),(649021031,2499999999),(1,0),0,79,false⟩
def b615 : Parcel := ⟨(13,63),⟨1569206000001000000,[]⟩,⟨2802244923081846153,[]⟩⟩
theorem h615 : chart.all (low r615 b615) = true := by decide +kernel
def r616 : Record := ⟨(13,63),(391,1919),(0,0),(0,0),(649021031,2499999999),(1,0),0,79,false⟩
def b616 : Parcel := ⟨(391,1919),⟨1569206000001000000,[]⟩,⟨2795078056270895140,[]⟩⟩
theorem h616 : chart.all (low r616 b616) = true := by decide +kernel
def r617 : Record := ⟨(391,1919),(49,239),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b617 : Parcel := ⟨(49,239),⟨1569206000001000000,[]⟩,⟨2787947755106938775,[]⟩⟩
theorem h617 : chart.all (low r617 b617) = true := by decide +kernel
def r618 : Record := ⟨(49,239),(131,639),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b618 : Parcel := ⟨(131,639),⟨1569206000001000000,[]⟩,⟨2780853740462900763,[]⟩⟩
theorem h618 : chart.all (low r618 b618) = true := by decide +kernel
def r619 : Record := ⟨(131,639),(197,959),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b619 : Parcel := ⟨(197,959),⟨1569206000001000000,[]⟩,⟨2773795736045482233,[]⟩⟩
theorem h619 : chart.all (low r619 b619) = true := by decide +kernel
def r620 : Record := ⟨(197,959),(1183,5759),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b620 : Parcel := ⟨(1183,5759),⟨1569206000001000000,[]⟩,⟨2771451022828199492,[]⟩⟩
theorem h620 : chart.all (low r620 b620) = true := by decide +kernel
def r621 : Record := ⟨(1183,5759),(37,179),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b621 : Parcel := ⟨(37,179),⟨1569206000001000000,[]⟩,⟨2769110270275135135,[]⟩⟩
theorem h621 : chart.all (low r621 b621) = true := by decide +kernel
def r622 : Record := ⟨(37,179),(593,2879),(0,0),(0,0),(649021031,2499999999),(1,0),0,80,false⟩
def b622 : Parcel := ⟨(593,2879),⟨1569206000001000000,[]⟩,⟨2764440607087487352,[]⟩⟩
theorem h622 : chart.all (low r622 b622) = true := by decide +kernel
def r623 : Record := ⟨(593,2879),(33,159),(0,0),(0,0),(649021031,2499999999),(1,0),0,80,false⟩
def b623 : Parcel := ⟨(33,159),⟨1569206000001000000,[]⟩,⟨2759786666671515151,[]⟩⟩
theorem h623 : chart.all (low r623 b623) = true := by decide +kernel
def r624 : Record := ⟨(33,159),(31,149),(0,0),(0,0),(649021031,2499999999),(1,0),0,80,false⟩
def b624 : Parcel := ⟨(31,149),⟨1569206000001000000,[]⟩,⟨2754222580650000000,[]⟩⟩
theorem h624 : chart.all (low r624 b624) = true := by decide +kernel
def r625 : Record := ⟨(31,149),(397,1919),(0,0),(0,0),(649021031,2499999999),(1,0),0,80,false⟩
def b625 : Parcel := ⟨(397,1919),⟨1569206000001000000,[]⟩,⟨2752835062977128463,[]⟩⟩
theorem h625 : chart.all (low r625 b625) = true := by decide +kernel
def r626 : Record := ⟨(397,1919),(199,959),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b626 : Parcel := ⟨(199,959),⟨1569206000001000000,[]⟩,⟨2745918391964623115,[]⟩⟩
theorem h626 : chart.all (low r626 b626) = true := by decide +kernel
def r627 : Record := ⟨(199,959),(133,639),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b627 : Parcel := ⟨(133,639),⟨1569206000001000000,[]⟩,⟨2739036390982255639,[]⟩⟩
theorem h627 : chart.all (low r627 b627) = true := by decide +kernel
def r628 : Record := ⟨(133,639),(5,23),(0,0),(0,0),(649021031,2499999999),(1,0),0,0,false⟩
def b628 : Parcel := ⟨(5,23),⟨1569206000001000000,[]⟩,⟨2732188800004800000,[]⟩⟩
theorem h628 : chart.all (low r628 b628) = true := by decide +kernel
def r629 : Record := ⟨(5,23),(401,1919),(0,0),(0,0),(649021031,2499999999),(1,0),0,81,false⟩
def b629 : Parcel := ⟨(401,1919),⟨1569206000001000000,[]⟩,⟨2725375361600798004,[]⟩⟩
theorem h629 : chart.all (low r629 b629) = true := by decide +kernel
end C94.Temporal.Speed
