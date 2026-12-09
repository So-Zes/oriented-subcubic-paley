module

public import Draft.Core.GateRowsData.K33_1Traces4
public import Draft.Core.GateRowsData.BicliqueRectangle14
public import Draft.Core.GateRowsData.BicliqueRectangle30
public import Draft.Core.GateRowsData.BicliqueRectangle52
public import Draft.Core.GateRowsData.BicliqueRectangle197
public import Draft.Core.GateRowsData.BicliqueRectangle198
public import Draft.Core.GateRowsData.BicliqueRectangle348
public import Draft.Core.GateRowsData.BicliqueRectangle367
public import Draft.Core.GateRowsData.BicliqueRectangle393
public import Draft.Core.GateRowsData.BicliqueRectangle394
public import Draft.Core.GateRowsData.BicliqueRectangle398
public import Draft.Core.GateRowsData.BicliqueRectangle399
public import Draft.Core.GateRowsData.BicliqueRectangle514
public import Draft.Core.GateRowsData.BicliqueRectangle560
public import Draft.Core.GateRowsData.BicliqueRectangle626
public import Draft.Core.GateRowsData.BicliqueRectangle897
public import Draft.Core.GateRowsData.BicliqueRectangle907
public import Draft.Core.GateRowsData.BicliqueRectangle946
public import Draft.Core.GateRowsData.BicliqueRectangle947
public import Draft.Core.GateRowsData.BicliqueRectangle948
public import Draft.Core.GateRowsData.BicliqueRectangle979
public import Draft.Core.GateRowsData.BicliqueRectangle1010
public import Draft.Core.GateRowsData.BicliqueRectangle1018
public import Draft.Core.GateRowsData.BicliqueRectangle1031
public import Draft.Core.GateRowsData.BicliqueRectangle1039
public import Draft.Core.GateRowsData.BicliqueRectangle1044
public import Draft.Core.GateRowsData.BicliqueRectangle1049
public import Draft.Core.GateRowsData.BicliqueRectangle1050
public import Draft.Core.GateRowsData.BicliqueRectangle1061
public import Draft.Core.GateRowsData.BicliqueRectangle1071
public import Draft.Core.GateRowsData.BicliqueRectangle1089
public import Draft.Core.GateRowsData.BicliqueRectangle1090
public import Draft.Core.GateRowsData.BicliqueRectangle1153
public import Draft.Core.GateRowsData.BicliqueRectangle1611
public import Draft.Core.GateRowsData.BicliqueRectangle1846
public import Draft.Core.GateRowsData.BicliqueRectangle1914
public import Draft.Core.GateRowsData.BicliqueRectangle1925
public import Draft.Core.GateRowsData.BicliqueRectangle1967
public import Draft.Core.GateRowsData.BicliqueRectangle2009
public import Draft.Core.GateRowsData.BicliqueRectangle2016
public import Draft.Core.GateRowsData.BicliqueRectangle2102
public import Draft.Core.GateRowsData.BicliqueRectangle2152
public import Draft.Core.GateRowsData.BicliqueRectangle2235
public import Draft.Core.GateRowsData.BicliqueRectangle3030
public import Draft.Core.GateRowsData.BicliqueRectangle3224
public import Draft.Core.GateRowsData.BicliqueRectangle3261
public import Draft.Core.GateRowsData.BicliqueRectangle3341

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels4

open K33_1Traces4 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011034141,GateStar.Bank.r001143114,GateStar.Bank.r001341420,GateStar.Bank.r001143024,GateStar.Bank.r004053201,GateStar.Bank.r005110143,GateStar.Bank.r001053204,GateStar.Bank.r133434024,GateStar.Bank.r001014513,GateStar.Bank.r004053111,GateStar.Bank.r014343234,GateStar.Bank.r001143105,GateStar.Bank.r014334243,GateStar.Bank.r023433144,GateStar.Bank.r001143015,GateStar.Bank.r234030111,GateStar.Bank.r004134543,GateStar.Bank.r012303114,GateStar.Bank.r004143534,GateStar.Bank.r004353414,GateStar.Bank.r002013243,GateStar.Bank.r345300441,GateStar.Bank.r014133012,GateStar.Bank.r001023243,GateStar.Bank.r004110243,GateStar.Bank.r002040234,GateStar.Bank.r004011423,GateStar.Bank.r004011243,GateStar.Bank.r001140234,GateStar.Bank.r004143012,GateStar.Bank.r001140432,GateStar.Bank.r013533144,GateStar.Bank.r001014243,GateStar.Bank.r015333144,GateStar.Bank.r233334051,GateStar.Bank.r013503111,GateStar.Bank.r023034534,GateStar.Bank.r005343234,GateStar.Bank.r004233354,GateStar.Bank.r004353234,GateStar.Bank.r004344243,GateStar.Bank.r005343243,GateStar.Bank.r001053213,GateStar.Bank.r004053210,GateStar.Bank.r004053201,GateStar.Bank.r004053111,GateStar.Bank.r005043210,GateStar.Bank.r013344234,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels4
