module

public import Draft.Core.GateRowsData.K33_0Traces25
public import Draft.Core.GateRowsData.BicliqueRectangle8
public import Draft.Core.GateRowsData.BicliqueRectangle17
public import Draft.Core.GateRowsData.BicliqueRectangle32
public import Draft.Core.GateRowsData.BicliqueRectangle35
public import Draft.Core.GateRowsData.BicliqueRectangle166
public import Draft.Core.GateRowsData.BicliqueRectangle181
public import Draft.Core.GateRowsData.BicliqueRectangle184
public import Draft.Core.GateRowsData.BicliqueRectangle243
public import Draft.Core.GateRowsData.BicliqueRectangle374
public import Draft.Core.GateRowsData.BicliqueRectangle377
public import Draft.Core.GateRowsData.BicliqueRectangle379
public import Draft.Core.GateRowsData.BicliqueRectangle392
public import Draft.Core.GateRowsData.BicliqueRectangle419
public import Draft.Core.GateRowsData.BicliqueRectangle420
public import Draft.Core.GateRowsData.BicliqueRectangle423
public import Draft.Core.GateRowsData.BicliqueRectangle504
public import Draft.Core.GateRowsData.BicliqueRectangle581
public import Draft.Core.GateRowsData.BicliqueRectangle808
public import Draft.Core.GateRowsData.BicliqueRectangle817
public import Draft.Core.GateRowsData.BicliqueRectangle944
public import Draft.Core.GateRowsData.BicliqueRectangle945
public import Draft.Core.GateRowsData.BicliqueRectangle1057
public import Draft.Core.GateRowsData.BicliqueRectangle1058
public import Draft.Core.GateRowsData.BicliqueRectangle1067
public import Draft.Core.GateRowsData.BicliqueRectangle1070
public import Draft.Core.GateRowsData.BicliqueRectangle1383
public import Draft.Core.GateRowsData.BicliqueRectangle1428
public import Draft.Core.GateRowsData.BicliqueRectangle2075
public import Draft.Core.GateRowsData.BicliqueRectangle2079
public import Draft.Core.GateRowsData.BicliqueRectangle2323
public import Draft.Core.GateRowsData.BicliqueRectangle2894
public import Draft.Core.GateRowsData.BicliqueRectangle2899
public import Draft.Core.GateRowsData.BicliqueRectangle3110
public import Draft.Core.GateRowsData.BicliqueRectangle3119
public import Draft.Core.GateRowsData.BicliqueRectangle3207
public import Draft.Core.GateRowsData.BicliqueRectangle3237
public import Draft.Core.GateRowsData.BicliqueRectangle3239
public import Draft.Core.GateRowsData.BicliqueRectangle3240
public import Draft.Core.GateRowsData.BicliqueRectangle3245
public import Draft.Core.GateRowsData.BicliqueRectangle3246
public import Draft.Core.GateRowsData.BicliqueRectangle3294
public import Draft.Core.GateRowsData.BicliqueRectangle3315

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels25

open K33_0Traces25 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r004051210,GateStar.Bank.r001140502,GateStar.Bank.r233335414,GateStar.Bank.r004051111,GateStar.Bank.r025000411,GateStar.Bank.r001050412,GateStar.Bank.r015000421,GateStar.Bank.r005041210,GateStar.Bank.r011401150,GateStar.Bank.r134433352,GateStar.Bank.r005110141,GateStar.Bank.r234343414,GateStar.Bank.r233334451,GateStar.Bank.r005041120,GateStar.Bank.r002014150,GateStar.Bank.r233335441,GateStar.Bank.r002140511,GateStar.Bank.r001140512,GateStar.Bank.r002150411,GateStar.Bank.r001141511,GateStar.Bank.r114000251,GateStar.Bank.r001150412,GateStar.Bank.r145333424,GateStar.Bank.r002150411,GateStar.Bank.r134443442,GateStar.Bank.r001014251,GateStar.Bank.r011501114,GateStar.Bank.r001114151,GateStar.Bank.r001051214,GateStar.Bank.r001150412,GateStar.Bank.r001015241,GateStar.Bank.r001051214,GateStar.Bank.r001140521,GateStar.Bank.r001250411,GateStar.Bank.r114000152,GateStar.Bank.r001150421,GateStar.Bank.r001014152,GateStar.Bank.r001051124,GateStar.Bank.r005110051,GateStar.Bank.r233334424,GateStar.Bank.r015000511,GateStar.Bank.r005110051,GateStar.Bank.r001015150,GateStar.Bank.r233334442,GateStar.Bank.r001150511,GateStar.Bank.r001150511,GateStar.Bank.r244333424,GateStar.Bank.r001150511,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels25
