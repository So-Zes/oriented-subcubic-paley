module

public import Draft.Core.GateRowsData.K33_0Traces19
public import Draft.Core.GateRowsData.BicliqueRectangle13
public import Draft.Core.GateRowsData.BicliqueRectangle17
public import Draft.Core.GateRowsData.BicliqueRectangle35
public import Draft.Core.GateRowsData.BicliqueRectangle94
public import Draft.Core.GateRowsData.BicliqueRectangle96
public import Draft.Core.GateRowsData.BicliqueRectangle111
public import Draft.Core.GateRowsData.BicliqueRectangle120
public import Draft.Core.GateRowsData.BicliqueRectangle241
public import Draft.Core.GateRowsData.BicliqueRectangle335
public import Draft.Core.GateRowsData.BicliqueRectangle365
public import Draft.Core.GateRowsData.BicliqueRectangle374
public import Draft.Core.GateRowsData.BicliqueRectangle377
public import Draft.Core.GateRowsData.BicliqueRectangle384
public import Draft.Core.GateRowsData.BicliqueRectangle390
public import Draft.Core.GateRowsData.BicliqueRectangle392
public import Draft.Core.GateRowsData.BicliqueRectangle419
public import Draft.Core.GateRowsData.BicliqueRectangle496
public import Draft.Core.GateRowsData.BicliqueRectangle581
public import Draft.Core.GateRowsData.BicliqueRectangle650
public import Draft.Core.GateRowsData.BicliqueRectangle802
public import Draft.Core.GateRowsData.BicliqueRectangle808
public import Draft.Core.GateRowsData.BicliqueRectangle817
public import Draft.Core.GateRowsData.BicliqueRectangle856
public import Draft.Core.GateRowsData.BicliqueRectangle945
public import Draft.Core.GateRowsData.BicliqueRectangle1057
public import Draft.Core.GateRowsData.BicliqueRectangle1058
public import Draft.Core.GateRowsData.BicliqueRectangle1226
public import Draft.Core.GateRowsData.BicliqueRectangle1379
public import Draft.Core.GateRowsData.BicliqueRectangle1383
public import Draft.Core.GateRowsData.BicliqueRectangle1385
public import Draft.Core.GateRowsData.BicliqueRectangle2276
public import Draft.Core.GateRowsData.BicliqueRectangle2897
public import Draft.Core.GateRowsData.BicliqueRectangle2899
public import Draft.Core.GateRowsData.BicliqueRectangle3001
public import Draft.Core.GateRowsData.BicliqueRectangle3003
public import Draft.Core.GateRowsData.BicliqueRectangle3018
public import Draft.Core.GateRowsData.BicliqueRectangle3090
public import Draft.Core.GateRowsData.BicliqueRectangle3110
public import Draft.Core.GateRowsData.BicliqueRectangle3118
public import Draft.Core.GateRowsData.BicliqueRectangle3119
public import Draft.Core.GateRowsData.BicliqueRectangle3207
public import Draft.Core.GateRowsData.BicliqueRectangle3209

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels19

open K33_0Traces19 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r134344451,GateStar.Bank.r134434451,GateStar.Bank.r002041214,GateStar.Bank.r002140421,GateStar.Bank.r001140422,GateStar.Bank.r002240411,GateStar.Bank.r001141421,GateStar.Bank.r114000242,GateStar.Bank.r001240412,GateStar.Bank.r145333451,GateStar.Bank.r002140421,GateStar.Bank.r011104412,GateStar.Bank.r001014242,GateStar.Bank.r011401214,GateStar.Bank.r001114142,GateStar.Bank.r001042214,GateStar.Bank.r001140422,GateStar.Bank.r001014242,GateStar.Bank.r001041224,GateStar.Bank.r005041210,GateStar.Bank.r005041120,GateStar.Bank.r133335424,GateStar.Bank.r001041511,GateStar.Bank.r024000511,GateStar.Bank.r004051210,GateStar.Bank.r011401150,GateStar.Bank.r002014150,GateStar.Bank.r133344424,GateStar.Bank.r001140115,GateStar.Bank.r001140502,GateStar.Bank.r134433352,GateStar.Bank.r133335442,GateStar.Bank.r002150411,GateStar.Bank.r001150412,GateStar.Bank.r002140511,GateStar.Bank.r001141511,GateStar.Bank.r145333424,GateStar.Bank.r001140512,GateStar.Bank.r114000251,GateStar.Bank.r002140511,GateStar.Bank.r134443442,GateStar.Bank.r001015241,GateStar.Bank.r011401115,GateStar.Bank.r001141115,GateStar.Bank.r001041215,GateStar.Bank.r001140512,GateStar.Bank.r001014251,GateStar.Bank.r001041215,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels19
