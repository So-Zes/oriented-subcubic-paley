module

public import Draft.Core.GateRowsData.K33_0Traces22
public import Draft.Core.GateRowsData.BicliqueRectangle17
public import Draft.Core.GateRowsData.BicliqueRectangle29
public import Draft.Core.GateRowsData.BicliqueRectangle76
public import Draft.Core.GateRowsData.BicliqueRectangle78
public import Draft.Core.GateRowsData.BicliqueRectangle96
public import Draft.Core.GateRowsData.BicliqueRectangle181
public import Draft.Core.GateRowsData.BicliqueRectangle184
public import Draft.Core.GateRowsData.BicliqueRectangle240
public import Draft.Core.GateRowsData.BicliqueRectangle241
public import Draft.Core.GateRowsData.BicliqueRectangle243
public import Draft.Core.GateRowsData.BicliqueRectangle244
public import Draft.Core.GateRowsData.BicliqueRectangle384
public import Draft.Core.GateRowsData.BicliqueRectangle385
public import Draft.Core.GateRowsData.BicliqueRectangle387
public import Draft.Core.GateRowsData.BicliqueRectangle389
public import Draft.Core.GateRowsData.BicliqueRectangle390
public import Draft.Core.GateRowsData.BicliqueRectangle392
public import Draft.Core.GateRowsData.BicliqueRectangle504
public import Draft.Core.GateRowsData.BicliqueRectangle817
public import Draft.Core.GateRowsData.BicliqueRectangle856
public import Draft.Core.GateRowsData.BicliqueRectangle910
public import Draft.Core.GateRowsData.BicliqueRectangle944
public import Draft.Core.GateRowsData.BicliqueRectangle1070
public import Draft.Core.GateRowsData.BicliqueRectangle1257
public import Draft.Core.GateRowsData.BicliqueRectangle1299
public import Draft.Core.GateRowsData.BicliqueRectangle1385
public import Draft.Core.GateRowsData.BicliqueRectangle1428
public import Draft.Core.GateRowsData.BicliqueRectangle1950
public import Draft.Core.GateRowsData.BicliqueRectangle1959
public import Draft.Core.GateRowsData.BicliqueRectangle2323
public import Draft.Core.GateRowsData.BicliqueRectangle2894
public import Draft.Core.GateRowsData.BicliqueRectangle2897
public import Draft.Core.GateRowsData.BicliqueRectangle2899
public import Draft.Core.GateRowsData.BicliqueRectangle3040
public import Draft.Core.GateRowsData.BicliqueRectangle3101
public import Draft.Core.GateRowsData.BicliqueRectangle3118
public import Draft.Core.GateRowsData.BicliqueRectangle3119
public import Draft.Core.GateRowsData.BicliqueRectangle3120
public import Draft.Core.GateRowsData.BicliqueRectangle3245
public import Draft.Core.GateRowsData.BicliqueRectangle3246
public import Draft.Core.GateRowsData.BicliqueRectangle3294

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels22

open K33_0Traces22 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001141214,GateStar.Bank.r134443451,GateStar.Bank.r001114241,GateStar.Bank.r014041111,GateStar.Bank.r134431454,GateStar.Bank.r001114141,GateStar.Bank.r014111141,GateStar.Bank.r134434451,GateStar.Bank.r001114141,GateStar.Bank.r014111141,GateStar.Bank.r011114141,GateStar.Bank.r134434451,GateStar.Bank.r001141412,GateStar.Bank.r001114241,GateStar.Bank.r001141214,GateStar.Bank.r002240411,GateStar.Bank.r011401214,GateStar.Bank.r001041224,GateStar.Bank.r011204411,GateStar.Bank.r001141124,GateStar.Bank.r001024241,GateStar.Bank.r001141421,GateStar.Bank.r001114142,GateStar.Bank.r001141124,GateStar.Bank.r114000242,GateStar.Bank.r233335414,GateStar.Bank.r005110141,GateStar.Bank.r233335441,GateStar.Bank.r004011511,GateStar.Bank.r001014511,GateStar.Bank.r004051111,GateStar.Bank.r234343414,GateStar.Bank.r133434442,GateStar.Bank.r025000411,GateStar.Bank.r002150411,GateStar.Bank.r011501114,GateStar.Bank.r001051214,GateStar.Bank.r134443442,GateStar.Bank.r001114151,GateStar.Bank.r001014251,GateStar.Bank.r001141511,GateStar.Bank.r001114151,GateStar.Bank.r001141115,GateStar.Bank.r114000251,GateStar.Bank.r001250411,GateStar.Bank.r001051124,GateStar.Bank.r001024151,GateStar.Bank.r114000152,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels22
