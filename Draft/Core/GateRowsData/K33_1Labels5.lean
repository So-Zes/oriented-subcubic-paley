module

public import Draft.Core.GateRowsData.K33_1Traces5
public import Draft.Core.GateRowsData.BicliqueRectangle30
public import Draft.Core.GateRowsData.BicliqueRectangle197
public import Draft.Core.GateRowsData.BicliqueRectangle227
public import Draft.Core.GateRowsData.BicliqueRectangle338
public import Draft.Core.GateRowsData.BicliqueRectangle393
public import Draft.Core.GateRowsData.BicliqueRectangle398
public import Draft.Core.GateRowsData.BicliqueRectangle525
public import Draft.Core.GateRowsData.BicliqueRectangle526
public import Draft.Core.GateRowsData.BicliqueRectangle527
public import Draft.Core.GateRowsData.BicliqueRectangle579
public import Draft.Core.GateRowsData.BicliqueRectangle871
public import Draft.Core.GateRowsData.BicliqueRectangle1046
public import Draft.Core.GateRowsData.BicliqueRectangle1056
public import Draft.Core.GateRowsData.BicliqueRectangle1059
public import Draft.Core.GateRowsData.BicliqueRectangle1060
public import Draft.Core.GateRowsData.BicliqueRectangle1071
public import Draft.Core.GateRowsData.BicliqueRectangle1080
public import Draft.Core.GateRowsData.BicliqueRectangle1081
public import Draft.Core.GateRowsData.BicliqueRectangle1397
public import Draft.Core.GateRowsData.BicliqueRectangle1400
public import Draft.Core.GateRowsData.BicliqueRectangle1515
public import Draft.Core.GateRowsData.BicliqueRectangle1613
public import Draft.Core.GateRowsData.BicliqueRectangle1635
public import Draft.Core.GateRowsData.BicliqueRectangle1805
public import Draft.Core.GateRowsData.BicliqueRectangle1810
public import Draft.Core.GateRowsData.BicliqueRectangle1878
public import Draft.Core.GateRowsData.BicliqueRectangle1881
public import Draft.Core.GateRowsData.BicliqueRectangle1883
public import Draft.Core.GateRowsData.BicliqueRectangle1884
public import Draft.Core.GateRowsData.BicliqueRectangle1885
public import Draft.Core.GateRowsData.BicliqueRectangle2009
public import Draft.Core.GateRowsData.BicliqueRectangle2016
public import Draft.Core.GateRowsData.BicliqueRectangle2029
public import Draft.Core.GateRowsData.BicliqueRectangle2089
public import Draft.Core.GateRowsData.BicliqueRectangle2092
public import Draft.Core.GateRowsData.BicliqueRectangle2192
public import Draft.Core.GateRowsData.BicliqueRectangle2235
public import Draft.Core.GateRowsData.BicliqueRectangle2286
public import Draft.Core.GateRowsData.BicliqueRectangle2297
public import Draft.Core.GateRowsData.BicliqueRectangle2333
public import Draft.Core.GateRowsData.BicliqueRectangle2334
public import Draft.Core.GateRowsData.BicliqueRectangle2353
public import Draft.Core.GateRowsData.BicliqueRectangle3030
public import Draft.Core.GateRowsData.BicliqueRectangle3223
public import Draft.Core.GateRowsData.BicliqueRectangle3224

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels5

open K33_1Traces5 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r005110143,GateStar.Bank.r014343234,GateStar.Bank.r233334051,GateStar.Bank.r001053204,GateStar.Bank.r002340510,GateStar.Bank.r014334243,GateStar.Bank.r001350411,GateStar.Bank.r023433144,GateStar.Bank.r001350501,GateStar.Bank.r233334024,GateStar.Bank.r001350501,GateStar.Bank.r001350510,GateStar.Bank.r024033444,GateStar.Bank.r015303111,GateStar.Bank.r005133111,GateStar.Bank.r004443234,GateStar.Bank.r002013513,GateStar.Bank.r005133021,GateStar.Bank.r004344423,GateStar.Bank.r015033111,GateStar.Bank.r001113153,GateStar.Bank.r005043201,GateStar.Bank.r011403015,GateStar.Bank.r133434024,GateStar.Bank.r001143105,GateStar.Bank.r005043111,GateStar.Bank.r001140135,GateStar.Bank.r001014513,GateStar.Bank.r011403105,GateStar.Bank.r001143015,GateStar.Bank.r024333144,GateStar.Bank.r233334024,GateStar.Bank.r013305445,GateStar.Bank.r013305544,GateStar.Bank.r023304112,GateStar.Bank.r013404535,GateStar.Bank.r034113111,GateStar.Bank.r013404445,GateStar.Bank.r013404544,GateStar.Bank.r013404355,GateStar.Bank.r034113112,GateStar.Bank.r013404553,GateStar.Bank.r013404535,GateStar.Bank.r012403321,GateStar.Bank.r014403535,GateStar.Bank.r034213111,GateStar.Bank.r012043231,GateStar.Bank.r012304123,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels5
