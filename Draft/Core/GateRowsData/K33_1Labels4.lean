import Draft.Core.GateRowsData.K33_1Traces4
import Draft.Core.GateRowsData.BicliqueRectangle14
import Draft.Core.GateRowsData.BicliqueRectangle30
import Draft.Core.GateRowsData.BicliqueRectangle52
import Draft.Core.GateRowsData.BicliqueRectangle197
import Draft.Core.GateRowsData.BicliqueRectangle198
import Draft.Core.GateRowsData.BicliqueRectangle348
import Draft.Core.GateRowsData.BicliqueRectangle367
import Draft.Core.GateRowsData.BicliqueRectangle393
import Draft.Core.GateRowsData.BicliqueRectangle394
import Draft.Core.GateRowsData.BicliqueRectangle398
import Draft.Core.GateRowsData.BicliqueRectangle399
import Draft.Core.GateRowsData.BicliqueRectangle514
import Draft.Core.GateRowsData.BicliqueRectangle560
import Draft.Core.GateRowsData.BicliqueRectangle626
import Draft.Core.GateRowsData.BicliqueRectangle897
import Draft.Core.GateRowsData.BicliqueRectangle907
import Draft.Core.GateRowsData.BicliqueRectangle946
import Draft.Core.GateRowsData.BicliqueRectangle947
import Draft.Core.GateRowsData.BicliqueRectangle948
import Draft.Core.GateRowsData.BicliqueRectangle979
import Draft.Core.GateRowsData.BicliqueRectangle1010
import Draft.Core.GateRowsData.BicliqueRectangle1018
import Draft.Core.GateRowsData.BicliqueRectangle1031
import Draft.Core.GateRowsData.BicliqueRectangle1039
import Draft.Core.GateRowsData.BicliqueRectangle1044
import Draft.Core.GateRowsData.BicliqueRectangle1049
import Draft.Core.GateRowsData.BicliqueRectangle1050
import Draft.Core.GateRowsData.BicliqueRectangle1061
import Draft.Core.GateRowsData.BicliqueRectangle1071
import Draft.Core.GateRowsData.BicliqueRectangle1089
import Draft.Core.GateRowsData.BicliqueRectangle1090
import Draft.Core.GateRowsData.BicliqueRectangle1153
import Draft.Core.GateRowsData.BicliqueRectangle1611
import Draft.Core.GateRowsData.BicliqueRectangle1846
import Draft.Core.GateRowsData.BicliqueRectangle1914
import Draft.Core.GateRowsData.BicliqueRectangle1925
import Draft.Core.GateRowsData.BicliqueRectangle1967
import Draft.Core.GateRowsData.BicliqueRectangle2009
import Draft.Core.GateRowsData.BicliqueRectangle2016
import Draft.Core.GateRowsData.BicliqueRectangle2102
import Draft.Core.GateRowsData.BicliqueRectangle2152
import Draft.Core.GateRowsData.BicliqueRectangle2235
import Draft.Core.GateRowsData.BicliqueRectangle3030
import Draft.Core.GateRowsData.BicliqueRectangle3224
import Draft.Core.GateRowsData.BicliqueRectangle3261
import Draft.Core.GateRowsData.BicliqueRectangle3341

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels4

open K33_1Traces4 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011034141,GateStar.Bank.r001143114,GateStar.Bank.r001341420,GateStar.Bank.r001143024,GateStar.Bank.r004053201,GateStar.Bank.r005110143,GateStar.Bank.r001053204,GateStar.Bank.r133434024,GateStar.Bank.r001014513,GateStar.Bank.r004053111,GateStar.Bank.r014343234,GateStar.Bank.r001143105,GateStar.Bank.r014334243,GateStar.Bank.r023433144,GateStar.Bank.r001143015,GateStar.Bank.r234030111,GateStar.Bank.r004134543,GateStar.Bank.r012303114,GateStar.Bank.r004143534,GateStar.Bank.r004353414,GateStar.Bank.r002013243,GateStar.Bank.r345300441,GateStar.Bank.r014133012,GateStar.Bank.r001023243,GateStar.Bank.r004110243,GateStar.Bank.r002040234,GateStar.Bank.r004011423,GateStar.Bank.r004011243,GateStar.Bank.r001140234,GateStar.Bank.r004143012,GateStar.Bank.r001140432,GateStar.Bank.r013533144,GateStar.Bank.r001014243,GateStar.Bank.r015333144,GateStar.Bank.r233334051,GateStar.Bank.r013503111,GateStar.Bank.r023034534,GateStar.Bank.r005343234,GateStar.Bank.r004233354,GateStar.Bank.r004353234,GateStar.Bank.r004344243,GateStar.Bank.r005343243,GateStar.Bank.r001053213,GateStar.Bank.r004053210,GateStar.Bank.r004053201,GateStar.Bank.r004053111,GateStar.Bank.r005043210,GateStar.Bank.r013344234,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels4
