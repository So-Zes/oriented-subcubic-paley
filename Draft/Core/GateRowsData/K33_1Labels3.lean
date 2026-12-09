module

public import Draft.Core.GateRowsData.K33_1Traces3
public import Draft.Core.GateRowsData.BicliqueRectangle3
public import Draft.Core.GateRowsData.BicliqueRectangle14
public import Draft.Core.GateRowsData.BicliqueRectangle221
public import Draft.Core.GateRowsData.BicliqueRectangle326
public import Draft.Core.GateRowsData.BicliqueRectangle399
public import Draft.Core.GateRowsData.BicliqueRectangle400
public import Draft.Core.GateRowsData.BicliqueRectangle709
public import Draft.Core.GateRowsData.BicliqueRectangle888
public import Draft.Core.GateRowsData.BicliqueRectangle897
public import Draft.Core.GateRowsData.BicliqueRectangle902
public import Draft.Core.GateRowsData.BicliqueRectangle907
public import Draft.Core.GateRowsData.BicliqueRectangle1009
public import Draft.Core.GateRowsData.BicliqueRectangle1018
public import Draft.Core.GateRowsData.BicliqueRectangle1019
public import Draft.Core.GateRowsData.BicliqueRectangle1021
public import Draft.Core.GateRowsData.BicliqueRectangle1022
public import Draft.Core.GateRowsData.BicliqueRectangle1023
public import Draft.Core.GateRowsData.BicliqueRectangle1024
public import Draft.Core.GateRowsData.BicliqueRectangle1029
public import Draft.Core.GateRowsData.BicliqueRectangle1030
public import Draft.Core.GateRowsData.BicliqueRectangle1045
public import Draft.Core.GateRowsData.BicliqueRectangle1047
public import Draft.Core.GateRowsData.BicliqueRectangle1055
public import Draft.Core.GateRowsData.BicliqueRectangle1084
public import Draft.Core.GateRowsData.BicliqueRectangle1085
public import Draft.Core.GateRowsData.BicliqueRectangle1091
public import Draft.Core.GateRowsData.BicliqueRectangle1093
public import Draft.Core.GateRowsData.BicliqueRectangle1152
public import Draft.Core.GateRowsData.BicliqueRectangle1222
public import Draft.Core.GateRowsData.BicliqueRectangle1227
public import Draft.Core.GateRowsData.BicliqueRectangle1369
public import Draft.Core.GateRowsData.BicliqueRectangle1396
public import Draft.Core.GateRowsData.BicliqueRectangle1399
public import Draft.Core.GateRowsData.BicliqueRectangle1629
public import Draft.Core.GateRowsData.BicliqueRectangle1745
public import Draft.Core.GateRowsData.BicliqueRectangle1758
public import Draft.Core.GateRowsData.BicliqueRectangle1897
public import Draft.Core.GateRowsData.BicliqueRectangle1907
public import Draft.Core.GateRowsData.BicliqueRectangle1947
public import Draft.Core.GateRowsData.BicliqueRectangle1954
public import Draft.Core.GateRowsData.BicliqueRectangle1957
public import Draft.Core.GateRowsData.BicliqueRectangle1968
public import Draft.Core.GateRowsData.BicliqueRectangle3136
public import Draft.Core.GateRowsData.BicliqueRectangle3185
public import Draft.Core.GateRowsData.BicliqueRectangle3340

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels3

open K33_1Traces3 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r005133444,GateStar.Bank.r014034543,GateStar.Bank.r004134453,GateStar.Bank.r005133453,GateStar.Bank.r012330141,GateStar.Bank.r011313104,GateStar.Bank.r004143435,GateStar.Bank.r004344414,GateStar.Bank.r014043534,GateStar.Bank.r005343414,GateStar.Bank.r144003444,GateStar.Bank.r001113143,GateStar.Bank.r004143444,GateStar.Bank.r004443144,GateStar.Bank.r002113143,GateStar.Bank.r345300414,GateStar.Bank.r014133021,GateStar.Bank.r004344513,GateStar.Bank.r005343513,GateStar.Bank.r135030444,GateStar.Bank.r001143123,GateStar.Bank.r011403014,GateStar.Bank.r004143210,GateStar.Bank.r004143120,GateStar.Bank.r004011413,GateStar.Bank.r004143201,GateStar.Bank.r004011143,GateStar.Bank.r004143111,GateStar.Bank.r004143021,GateStar.Bank.r004011423,GateStar.Bank.r004143012,GateStar.Bank.r011034140,GateStar.Bank.r013134444,GateStar.Bank.r013443135,GateStar.Bank.r004011143,GateStar.Bank.r004143111,GateStar.Bank.r011104143,GateStar.Bank.r004011243,GateStar.Bank.r001134240,GateStar.Bank.r004143021,GateStar.Bank.r011403104,GateStar.Bank.r013143435,GateStar.Bank.r013434144,GateStar.Bank.r001014143,GateStar.Bank.r011104413,GateStar.Bank.r001143114,GateStar.Bank.r001014243,GateStar.Bank.r014043111,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels3
