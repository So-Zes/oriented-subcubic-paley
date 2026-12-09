module

public import Draft.Core.GateRowsData.K33_1Traces1
public import Draft.Core.GateRowsData.BicliqueRectangle52
public import Draft.Core.GateRowsData.BicliqueRectangle198
public import Draft.Core.GateRowsData.BicliqueRectangle227
public import Draft.Core.GateRowsData.BicliqueRectangle400
public import Draft.Core.GateRowsData.BicliqueRectangle560
public import Draft.Core.GateRowsData.BicliqueRectangle579
public import Draft.Core.GateRowsData.BicliqueRectangle664
public import Draft.Core.GateRowsData.BicliqueRectangle709
public import Draft.Core.GateRowsData.BicliqueRectangle938
public import Draft.Core.GateRowsData.BicliqueRectangle950
public import Draft.Core.GateRowsData.BicliqueRectangle1025
public import Draft.Core.GateRowsData.BicliqueRectangle1026
public import Draft.Core.GateRowsData.BicliqueRectangle1039
public import Draft.Core.GateRowsData.BicliqueRectangle1042
public import Draft.Core.GateRowsData.BicliqueRectangle1043
public import Draft.Core.GateRowsData.BicliqueRectangle1044
public import Draft.Core.GateRowsData.BicliqueRectangle1046
public import Draft.Core.GateRowsData.BicliqueRectangle1047
public import Draft.Core.GateRowsData.BicliqueRectangle1049
public import Draft.Core.GateRowsData.BicliqueRectangle1050
public import Draft.Core.GateRowsData.BicliqueRectangle1051
public import Draft.Core.GateRowsData.BicliqueRectangle1056
public import Draft.Core.GateRowsData.BicliqueRectangle1062
public import Draft.Core.GateRowsData.BicliqueRectangle1063
public import Draft.Core.GateRowsData.BicliqueRectangle1064
public import Draft.Core.GateRowsData.BicliqueRectangle1080
public import Draft.Core.GateRowsData.BicliqueRectangle1081
public import Draft.Core.GateRowsData.BicliqueRectangle1083
public import Draft.Core.GateRowsData.BicliqueRectangle1084
public import Draft.Core.GateRowsData.BicliqueRectangle1085
public import Draft.Core.GateRowsData.BicliqueRectangle1088
public import Draft.Core.GateRowsData.BicliqueRectangle1089
public import Draft.Core.GateRowsData.BicliqueRectangle1090
public import Draft.Core.GateRowsData.BicliqueRectangle1091
public import Draft.Core.GateRowsData.BicliqueRectangle1092
public import Draft.Core.GateRowsData.BicliqueRectangle1093
public import Draft.Core.GateRowsData.BicliqueRectangle1670
public import Draft.Core.GateRowsData.BicliqueRectangle1671
public import Draft.Core.GateRowsData.BicliqueRectangle1695
public import Draft.Core.GateRowsData.BicliqueRectangle1914
public import Draft.Core.GateRowsData.BicliqueRectangle1947
public import Draft.Core.GateRowsData.BicliqueRectangle1957
public import Draft.Core.GateRowsData.BicliqueRectangle2152
public import Draft.Core.GateRowsData.BicliqueRectangle2286
public import Draft.Core.GateRowsData.BicliqueRectangle3316

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels1

open K33_1Traces1 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r004353414,GateStar.Bank.r004344153,GateStar.Bank.r004344513,GateStar.Bank.r001143123,GateStar.Bank.r001023243,GateStar.Bank.r004233354,GateStar.Bank.r005133111,GateStar.Bank.r005133021,GateStar.Bank.r013503111,GateStar.Bank.r004353234,GateStar.Bank.r024033444,GateStar.Bank.r004443234,GateStar.Bank.r004344243,GateStar.Bank.r001053213,GateStar.Bank.r004344423,GateStar.Bank.r001113153,GateStar.Bank.r005043444,GateStar.Bank.r005043534,GateStar.Bank.r005043543,GateStar.Bank.r004044543,GateStar.Bank.r005043543,GateStar.Bank.r004053534,GateStar.Bank.r004353504,GateStar.Bank.r005343504,GateStar.Bank.r005133354,GateStar.Bank.r005133444,GateStar.Bank.r005133453,GateStar.Bank.r013035543,GateStar.Bank.r014034543,GateStar.Bank.r013044534,GateStar.Bank.r002043213,GateStar.Bank.r014043534,GateStar.Bank.r002113143,GateStar.Bank.r002013243,GateStar.Bank.r005343144,GateStar.Bank.r005343414,GateStar.Bank.r005343513,GateStar.Bank.r023034534,GateStar.Bank.r002013513,GateStar.Bank.r005343234,GateStar.Bank.r005343243,GateStar.Bank.r013035444,GateStar.Bank.r005133354,GateStar.Bank.r013035543,GateStar.Bank.r345003144,GateStar.Bank.r004143344,GateStar.Bank.r004143345,GateStar.Bank.r004344144,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels1
