import Draft.Core.GateRowsData.K33_0Traces19
import Draft.Core.GateRowsData.BicliqueRectangle13
import Draft.Core.GateRowsData.BicliqueRectangle17
import Draft.Core.GateRowsData.BicliqueRectangle35
import Draft.Core.GateRowsData.BicliqueRectangle94
import Draft.Core.GateRowsData.BicliqueRectangle96
import Draft.Core.GateRowsData.BicliqueRectangle111
import Draft.Core.GateRowsData.BicliqueRectangle120
import Draft.Core.GateRowsData.BicliqueRectangle241
import Draft.Core.GateRowsData.BicliqueRectangle335
import Draft.Core.GateRowsData.BicliqueRectangle365
import Draft.Core.GateRowsData.BicliqueRectangle374
import Draft.Core.GateRowsData.BicliqueRectangle377
import Draft.Core.GateRowsData.BicliqueRectangle384
import Draft.Core.GateRowsData.BicliqueRectangle390
import Draft.Core.GateRowsData.BicliqueRectangle392
import Draft.Core.GateRowsData.BicliqueRectangle419
import Draft.Core.GateRowsData.BicliqueRectangle496
import Draft.Core.GateRowsData.BicliqueRectangle581
import Draft.Core.GateRowsData.BicliqueRectangle650
import Draft.Core.GateRowsData.BicliqueRectangle802
import Draft.Core.GateRowsData.BicliqueRectangle808
import Draft.Core.GateRowsData.BicliqueRectangle817
import Draft.Core.GateRowsData.BicliqueRectangle856
import Draft.Core.GateRowsData.BicliqueRectangle945
import Draft.Core.GateRowsData.BicliqueRectangle1057
import Draft.Core.GateRowsData.BicliqueRectangle1058
import Draft.Core.GateRowsData.BicliqueRectangle1226
import Draft.Core.GateRowsData.BicliqueRectangle1379
import Draft.Core.GateRowsData.BicliqueRectangle1383
import Draft.Core.GateRowsData.BicliqueRectangle1385
import Draft.Core.GateRowsData.BicliqueRectangle2276
import Draft.Core.GateRowsData.BicliqueRectangle2897
import Draft.Core.GateRowsData.BicliqueRectangle2899
import Draft.Core.GateRowsData.BicliqueRectangle3001
import Draft.Core.GateRowsData.BicliqueRectangle3003
import Draft.Core.GateRowsData.BicliqueRectangle3018
import Draft.Core.GateRowsData.BicliqueRectangle3090
import Draft.Core.GateRowsData.BicliqueRectangle3110
import Draft.Core.GateRowsData.BicliqueRectangle3118
import Draft.Core.GateRowsData.BicliqueRectangle3119
import Draft.Core.GateRowsData.BicliqueRectangle3207
import Draft.Core.GateRowsData.BicliqueRectangle3209

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels19

open K33_0Traces19 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r134344451,GateStar.Bank.r134434451,GateStar.Bank.r002041214,GateStar.Bank.r002140421,GateStar.Bank.r001140422,GateStar.Bank.r002240411,GateStar.Bank.r001141421,GateStar.Bank.r114000242,GateStar.Bank.r001240412,GateStar.Bank.r145333451,GateStar.Bank.r002140421,GateStar.Bank.r011104412,GateStar.Bank.r001014242,GateStar.Bank.r011401214,GateStar.Bank.r001114142,GateStar.Bank.r001042214,GateStar.Bank.r001140422,GateStar.Bank.r001014242,GateStar.Bank.r001041224,GateStar.Bank.r005041210,GateStar.Bank.r005041120,GateStar.Bank.r133335424,GateStar.Bank.r001041511,GateStar.Bank.r024000511,GateStar.Bank.r004051210,GateStar.Bank.r011401150,GateStar.Bank.r002014150,GateStar.Bank.r133344424,GateStar.Bank.r001140115,GateStar.Bank.r001140502,GateStar.Bank.r134433352,GateStar.Bank.r133335442,GateStar.Bank.r002150411,GateStar.Bank.r001150412,GateStar.Bank.r002140511,GateStar.Bank.r001141511,GateStar.Bank.r145333424,GateStar.Bank.r001140512,GateStar.Bank.r114000251,GateStar.Bank.r002140511,GateStar.Bank.r134443442,GateStar.Bank.r001015241,GateStar.Bank.r011401115,GateStar.Bank.r001141115,GateStar.Bank.r001041215,GateStar.Bank.r001140512,GateStar.Bank.r001014251,GateStar.Bank.r001041215,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels19
