import Draft.Core.GateRowsData.K33_0Traces22
import Draft.Core.GateRowsData.BicliqueRectangle17
import Draft.Core.GateRowsData.BicliqueRectangle29
import Draft.Core.GateRowsData.BicliqueRectangle76
import Draft.Core.GateRowsData.BicliqueRectangle78
import Draft.Core.GateRowsData.BicliqueRectangle96
import Draft.Core.GateRowsData.BicliqueRectangle181
import Draft.Core.GateRowsData.BicliqueRectangle184
import Draft.Core.GateRowsData.BicliqueRectangle240
import Draft.Core.GateRowsData.BicliqueRectangle241
import Draft.Core.GateRowsData.BicliqueRectangle243
import Draft.Core.GateRowsData.BicliqueRectangle244
import Draft.Core.GateRowsData.BicliqueRectangle384
import Draft.Core.GateRowsData.BicliqueRectangle385
import Draft.Core.GateRowsData.BicliqueRectangle387
import Draft.Core.GateRowsData.BicliqueRectangle389
import Draft.Core.GateRowsData.BicliqueRectangle390
import Draft.Core.GateRowsData.BicliqueRectangle392
import Draft.Core.GateRowsData.BicliqueRectangle504
import Draft.Core.GateRowsData.BicliqueRectangle817
import Draft.Core.GateRowsData.BicliqueRectangle856
import Draft.Core.GateRowsData.BicliqueRectangle910
import Draft.Core.GateRowsData.BicliqueRectangle944
import Draft.Core.GateRowsData.BicliqueRectangle1070
import Draft.Core.GateRowsData.BicliqueRectangle1257
import Draft.Core.GateRowsData.BicliqueRectangle1299
import Draft.Core.GateRowsData.BicliqueRectangle1385
import Draft.Core.GateRowsData.BicliqueRectangle1428
import Draft.Core.GateRowsData.BicliqueRectangle1950
import Draft.Core.GateRowsData.BicliqueRectangle1959
import Draft.Core.GateRowsData.BicliqueRectangle2323
import Draft.Core.GateRowsData.BicliqueRectangle2894
import Draft.Core.GateRowsData.BicliqueRectangle2897
import Draft.Core.GateRowsData.BicliqueRectangle2899
import Draft.Core.GateRowsData.BicliqueRectangle3040
import Draft.Core.GateRowsData.BicliqueRectangle3101
import Draft.Core.GateRowsData.BicliqueRectangle3118
import Draft.Core.GateRowsData.BicliqueRectangle3119
import Draft.Core.GateRowsData.BicliqueRectangle3120
import Draft.Core.GateRowsData.BicliqueRectangle3245
import Draft.Core.GateRowsData.BicliqueRectangle3246
import Draft.Core.GateRowsData.BicliqueRectangle3294

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels22

open K33_0Traces22 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001141214,GateStar.Bank.r134443451,GateStar.Bank.r001114241,GateStar.Bank.r014041111,GateStar.Bank.r134431454,GateStar.Bank.r001114141,GateStar.Bank.r014111141,GateStar.Bank.r134434451,GateStar.Bank.r001114141,GateStar.Bank.r014111141,GateStar.Bank.r011114141,GateStar.Bank.r134434451,GateStar.Bank.r001141412,GateStar.Bank.r001114241,GateStar.Bank.r001141214,GateStar.Bank.r002240411,GateStar.Bank.r011401214,GateStar.Bank.r001041224,GateStar.Bank.r011204411,GateStar.Bank.r001141124,GateStar.Bank.r001024241,GateStar.Bank.r001141421,GateStar.Bank.r001114142,GateStar.Bank.r001141124,GateStar.Bank.r114000242,GateStar.Bank.r233335414,GateStar.Bank.r005110141,GateStar.Bank.r233335441,GateStar.Bank.r004011511,GateStar.Bank.r001014511,GateStar.Bank.r004051111,GateStar.Bank.r234343414,GateStar.Bank.r133434442,GateStar.Bank.r025000411,GateStar.Bank.r002150411,GateStar.Bank.r011501114,GateStar.Bank.r001051214,GateStar.Bank.r134443442,GateStar.Bank.r001114151,GateStar.Bank.r001014251,GateStar.Bank.r001141511,GateStar.Bank.r001114151,GateStar.Bank.r001141115,GateStar.Bank.r114000251,GateStar.Bank.r001250411,GateStar.Bank.r001051124,GateStar.Bank.r001024151,GateStar.Bank.r114000152,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels22
