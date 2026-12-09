module

public import Draft.Core.GateRowsData.K33_0Traces15
public import Draft.Core.GateRowsData.BicliqueRectangle226
public import Draft.Core.GateRowsData.BicliqueRectangle238
public import Draft.Core.GateRowsData.BicliqueRectangle239
public import Draft.Core.GateRowsData.BicliqueRectangle251
public import Draft.Core.GateRowsData.BicliqueRectangle266
public import Draft.Core.GateRowsData.BicliqueRectangle271
public import Draft.Core.GateRowsData.BicliqueRectangle279
public import Draft.Core.GateRowsData.BicliqueRectangle298
public import Draft.Core.GateRowsData.BicliqueRectangle300
public import Draft.Core.GateRowsData.BicliqueRectangle712
public import Draft.Core.GateRowsData.BicliqueRectangle1240
public import Draft.Core.GateRowsData.BicliqueRectangle1262
public import Draft.Core.GateRowsData.BicliqueRectangle1277
public import Draft.Core.GateRowsData.BicliqueRectangle1520
public import Draft.Core.GateRowsData.BicliqueRectangle1562
public import Draft.Core.GateRowsData.BicliqueRectangle1564
public import Draft.Core.GateRowsData.BicliqueRectangle1699
public import Draft.Core.GateRowsData.BicliqueRectangle1704
public import Draft.Core.GateRowsData.BicliqueRectangle1721
public import Draft.Core.GateRowsData.BicliqueRectangle1723
public import Draft.Core.GateRowsData.BicliqueRectangle1773
public import Draft.Core.GateRowsData.BicliqueRectangle1776
public import Draft.Core.GateRowsData.BicliqueRectangle1814
public import Draft.Core.GateRowsData.BicliqueRectangle1912
public import Draft.Core.GateRowsData.BicliqueRectangle2083
public import Draft.Core.GateRowsData.BicliqueRectangle2086
public import Draft.Core.GateRowsData.BicliqueRectangle2210
public import Draft.Core.GateRowsData.BicliqueRectangle2384
public import Draft.Core.GateRowsData.BicliqueRectangle2422
public import Draft.Core.GateRowsData.BicliqueRectangle2451
public import Draft.Core.GateRowsData.BicliqueRectangle2486
public import Draft.Core.GateRowsData.BicliqueRectangle2490
public import Draft.Core.GateRowsData.BicliqueRectangle2502
public import Draft.Core.GateRowsData.BicliqueRectangle2510
public import Draft.Core.GateRowsData.BicliqueRectangle2639
public import Draft.Core.GateRowsData.BicliqueRectangle2664
public import Draft.Core.GateRowsData.BicliqueRectangle2722
public import Draft.Core.GateRowsData.BicliqueRectangle2745
public import Draft.Core.GateRowsData.BicliqueRectangle2749
public import Draft.Core.GateRowsData.BicliqueRectangle2788
public import Draft.Core.GateRowsData.BicliqueRectangle2789
public import Draft.Core.GateRowsData.BicliqueRectangle2959
public import Draft.Core.GateRowsData.BicliqueRectangle3356
public import Draft.Core.GateRowsData.BicliqueRectangle3388

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels15

open K33_0Traces15 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r035433424,GateStar.Bank.r015030211,GateStar.Bank.r013501111,GateStar.Bank.r011203051,GateStar.Bank.r444033424,GateStar.Bank.r034443424,GateStar.Bank.r015030112,GateStar.Bank.r001113250,GateStar.Bank.r345303442,GateStar.Bank.r012131510,GateStar.Bank.r011123501,GateStar.Bank.r034453442,GateStar.Bank.r044434424,GateStar.Bank.r001123511,GateStar.Bank.r034443452,GateStar.Bank.r001113251,GateStar.Bank.r013051211,GateStar.Bank.r044434424,GateStar.Bank.r002113151,GateStar.Bank.r013111151,GateStar.Bank.r011113151,GateStar.Bank.r034434452,GateStar.Bank.r001131512,GateStar.Bank.r001113251,GateStar.Bank.r001131215,GateStar.Bank.r044434523,GateStar.Bank.r035443442,GateStar.Bank.r001123151,GateStar.Bank.r001131521,GateStar.Bank.r001113152,GateStar.Bank.r001131125,GateStar.Bank.r123300121,GateStar.Bank.r045303544,GateStar.Bank.r045303454,GateStar.Bank.r034350445,GateStar.Bank.r013311112,GateStar.Bank.r023311102,GateStar.Bank.r045303454,GateStar.Bank.r012103231,GateStar.Bank.r034404553,GateStar.Bank.r013231211,GateStar.Bank.r034450445,GateStar.Bank.r013231112,GateStar.Bank.r013131221,GateStar.Bank.r034450445,GateStar.Bank.r013131212,GateStar.Bank.r044404454,GateStar.Bank.r012131213,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels15
