module

public import Draft.Core.GateRowsData.K33_1Traces0
public import Draft.Core.GateRowsData.BicliqueRectangle221
public import Draft.Core.GateRowsData.BicliqueRectangle935
public import Draft.Core.GateRowsData.BicliqueRectangle936
public import Draft.Core.GateRowsData.BicliqueRectangle937
public import Draft.Core.GateRowsData.BicliqueRectangle938
public import Draft.Core.GateRowsData.BicliqueRectangle950
public import Draft.Core.GateRowsData.BicliqueRectangle1007
public import Draft.Core.GateRowsData.BicliqueRectangle1008
public import Draft.Core.GateRowsData.BicliqueRectangle1009
public import Draft.Core.GateRowsData.BicliqueRectangle1010
public import Draft.Core.GateRowsData.BicliqueRectangle1025
public import Draft.Core.GateRowsData.BicliqueRectangle1026
public import Draft.Core.GateRowsData.BicliqueRectangle1027
public import Draft.Core.GateRowsData.BicliqueRectangle1029
public import Draft.Core.GateRowsData.BicliqueRectangle1030
public import Draft.Core.GateRowsData.BicliqueRectangle1031
public import Draft.Core.GateRowsData.BicliqueRectangle1042
public import Draft.Core.GateRowsData.BicliqueRectangle1045
public import Draft.Core.GateRowsData.BicliqueRectangle1048
public import Draft.Core.GateRowsData.BicliqueRectangle1051
public import Draft.Core.GateRowsData.BicliqueRectangle1053
public import Draft.Core.GateRowsData.BicliqueRectangle1054
public import Draft.Core.GateRowsData.BicliqueRectangle1055
public import Draft.Core.GateRowsData.BicliqueRectangle1062
public import Draft.Core.GateRowsData.BicliqueRectangle1092
public import Draft.Core.GateRowsData.BicliqueRectangle1369
public import Draft.Core.GateRowsData.BicliqueRectangle1611
public import Draft.Core.GateRowsData.BicliqueRectangle1629
public import Draft.Core.GateRowsData.BicliqueRectangle1670
public import Draft.Core.GateRowsData.BicliqueRectangle1967
public import Draft.Core.GateRowsData.BicliqueRectangle1968
public import Draft.Core.GateRowsData.BicliqueRectangle2089
public import Draft.Core.GateRowsData.BicliqueRectangle2092
public import Draft.Core.GateRowsData.BicliqueRectangle2176
public import Draft.Core.GateRowsData.BicliqueRectangle2290
public import Draft.Core.GateRowsData.BicliqueRectangle2784
public import Draft.Core.GateRowsData.BicliqueRectangle2962
public import Draft.Core.GateRowsData.BicliqueRectangle3136
public import Draft.Core.GateRowsData.BicliqueRectangle3185
public import Draft.Core.GateRowsData.BicliqueRectangle3261
public import Draft.Core.GateRowsData.BicliqueRectangle3316
public import Draft.Core.GateRowsData.BicliqueRectangle3318
public import Draft.Core.GateRowsData.BicliqueRectangle3340
public import Draft.Core.GateRowsData.BicliqueRectangle3341

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels0

open K33_1Traces0 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r123303111,GateStar.Bank.r045030444,GateStar.Bank.r024303111,GateStar.Bank.r345003144,GateStar.Bank.r345030144,GateStar.Bank.r012330141,GateStar.Bank.r144003444,GateStar.Bank.r345300414,GateStar.Bank.r012303114,GateStar.Bank.r345300441,GateStar.Bank.r135030444,GateStar.Bank.r015303111,GateStar.Bank.r015033111,GateStar.Bank.r123303111,GateStar.Bank.r004044443,GateStar.Bank.r004044444,GateStar.Bank.r004044453,GateStar.Bank.r005043444,GateStar.Bank.r004044543,GateStar.Bank.r004044453,GateStar.Bank.r023133111,GateStar.Bank.r004053534,GateStar.Bank.r005343504,GateStar.Bank.r045030444,GateStar.Bank.r023133111,GateStar.Bank.r004443054,GateStar.Bank.r004353504,GateStar.Bank.r013035444,GateStar.Bank.r004134443,GateStar.Bank.r004134444,GateStar.Bank.r004134453,GateStar.Bank.r234030111,GateStar.Bank.r004134543,GateStar.Bank.r004443135,GateStar.Bank.r004143344,GateStar.Bank.r004143345,GateStar.Bank.r004143354,GateStar.Bank.r011313104,GateStar.Bank.r004143435,GateStar.Bank.r001113143,GateStar.Bank.r004143444,GateStar.Bank.r014133021,GateStar.Bank.r004143534,GateStar.Bank.r014133012,GateStar.Bank.r004344144,GateStar.Bank.r004353144,GateStar.Bank.r004344414,GateStar.Bank.r004443144,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels0
