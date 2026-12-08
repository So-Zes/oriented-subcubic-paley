import Draft.Core.GateRowsData.K33_1Traces3
import Draft.Core.GateRowsData.BicliqueRectangle3
import Draft.Core.GateRowsData.BicliqueRectangle14
import Draft.Core.GateRowsData.BicliqueRectangle221
import Draft.Core.GateRowsData.BicliqueRectangle326
import Draft.Core.GateRowsData.BicliqueRectangle399
import Draft.Core.GateRowsData.BicliqueRectangle400
import Draft.Core.GateRowsData.BicliqueRectangle709
import Draft.Core.GateRowsData.BicliqueRectangle888
import Draft.Core.GateRowsData.BicliqueRectangle897
import Draft.Core.GateRowsData.BicliqueRectangle902
import Draft.Core.GateRowsData.BicliqueRectangle907
import Draft.Core.GateRowsData.BicliqueRectangle1009
import Draft.Core.GateRowsData.BicliqueRectangle1018
import Draft.Core.GateRowsData.BicliqueRectangle1019
import Draft.Core.GateRowsData.BicliqueRectangle1021
import Draft.Core.GateRowsData.BicliqueRectangle1022
import Draft.Core.GateRowsData.BicliqueRectangle1023
import Draft.Core.GateRowsData.BicliqueRectangle1024
import Draft.Core.GateRowsData.BicliqueRectangle1029
import Draft.Core.GateRowsData.BicliqueRectangle1030
import Draft.Core.GateRowsData.BicliqueRectangle1045
import Draft.Core.GateRowsData.BicliqueRectangle1047
import Draft.Core.GateRowsData.BicliqueRectangle1055
import Draft.Core.GateRowsData.BicliqueRectangle1084
import Draft.Core.GateRowsData.BicliqueRectangle1085
import Draft.Core.GateRowsData.BicliqueRectangle1091
import Draft.Core.GateRowsData.BicliqueRectangle1093
import Draft.Core.GateRowsData.BicliqueRectangle1152
import Draft.Core.GateRowsData.BicliqueRectangle1222
import Draft.Core.GateRowsData.BicliqueRectangle1227
import Draft.Core.GateRowsData.BicliqueRectangle1369
import Draft.Core.GateRowsData.BicliqueRectangle1396
import Draft.Core.GateRowsData.BicliqueRectangle1399
import Draft.Core.GateRowsData.BicliqueRectangle1629
import Draft.Core.GateRowsData.BicliqueRectangle1745
import Draft.Core.GateRowsData.BicliqueRectangle1758
import Draft.Core.GateRowsData.BicliqueRectangle1897
import Draft.Core.GateRowsData.BicliqueRectangle1907
import Draft.Core.GateRowsData.BicliqueRectangle1947
import Draft.Core.GateRowsData.BicliqueRectangle1954
import Draft.Core.GateRowsData.BicliqueRectangle1957
import Draft.Core.GateRowsData.BicliqueRectangle1968
import Draft.Core.GateRowsData.BicliqueRectangle3136
import Draft.Core.GateRowsData.BicliqueRectangle3185
import Draft.Core.GateRowsData.BicliqueRectangle3340

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels3

open K33_1Traces3 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r005133444,GateStar.Bank.r014034543,GateStar.Bank.r004134453,GateStar.Bank.r005133453,GateStar.Bank.r012330141,GateStar.Bank.r011313104,GateStar.Bank.r004143435,GateStar.Bank.r004344414,GateStar.Bank.r014043534,GateStar.Bank.r005343414,GateStar.Bank.r144003444,GateStar.Bank.r001113143,GateStar.Bank.r004143444,GateStar.Bank.r004443144,GateStar.Bank.r002113143,GateStar.Bank.r345300414,GateStar.Bank.r014133021,GateStar.Bank.r004344513,GateStar.Bank.r005343513,GateStar.Bank.r135030444,GateStar.Bank.r001143123,GateStar.Bank.r011403014,GateStar.Bank.r004143210,GateStar.Bank.r004143120,GateStar.Bank.r004011413,GateStar.Bank.r004143201,GateStar.Bank.r004011143,GateStar.Bank.r004143111,GateStar.Bank.r004143021,GateStar.Bank.r004011423,GateStar.Bank.r004143012,GateStar.Bank.r011034140,GateStar.Bank.r013134444,GateStar.Bank.r013443135,GateStar.Bank.r004011143,GateStar.Bank.r004143111,GateStar.Bank.r011104143,GateStar.Bank.r004011243,GateStar.Bank.r001134240,GateStar.Bank.r004143021,GateStar.Bank.r011403104,GateStar.Bank.r013143435,GateStar.Bank.r013434144,GateStar.Bank.r001014143,GateStar.Bank.r011104413,GateStar.Bank.r001143114,GateStar.Bank.r001014243,GateStar.Bank.r014043111,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels3
