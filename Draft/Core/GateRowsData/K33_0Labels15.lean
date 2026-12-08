import Draft.Core.GateRowsData.K33_0Traces15
import Draft.Core.GateRowsData.BicliqueRectangle226
import Draft.Core.GateRowsData.BicliqueRectangle238
import Draft.Core.GateRowsData.BicliqueRectangle239
import Draft.Core.GateRowsData.BicliqueRectangle251
import Draft.Core.GateRowsData.BicliqueRectangle266
import Draft.Core.GateRowsData.BicliqueRectangle271
import Draft.Core.GateRowsData.BicliqueRectangle279
import Draft.Core.GateRowsData.BicliqueRectangle298
import Draft.Core.GateRowsData.BicliqueRectangle300
import Draft.Core.GateRowsData.BicliqueRectangle712
import Draft.Core.GateRowsData.BicliqueRectangle1240
import Draft.Core.GateRowsData.BicliqueRectangle1262
import Draft.Core.GateRowsData.BicliqueRectangle1277
import Draft.Core.GateRowsData.BicliqueRectangle1520
import Draft.Core.GateRowsData.BicliqueRectangle1562
import Draft.Core.GateRowsData.BicliqueRectangle1564
import Draft.Core.GateRowsData.BicliqueRectangle1699
import Draft.Core.GateRowsData.BicliqueRectangle1704
import Draft.Core.GateRowsData.BicliqueRectangle1721
import Draft.Core.GateRowsData.BicliqueRectangle1723
import Draft.Core.GateRowsData.BicliqueRectangle1773
import Draft.Core.GateRowsData.BicliqueRectangle1776
import Draft.Core.GateRowsData.BicliqueRectangle1814
import Draft.Core.GateRowsData.BicliqueRectangle1912
import Draft.Core.GateRowsData.BicliqueRectangle2083
import Draft.Core.GateRowsData.BicliqueRectangle2086
import Draft.Core.GateRowsData.BicliqueRectangle2210
import Draft.Core.GateRowsData.BicliqueRectangle2384
import Draft.Core.GateRowsData.BicliqueRectangle2422
import Draft.Core.GateRowsData.BicliqueRectangle2451
import Draft.Core.GateRowsData.BicliqueRectangle2486
import Draft.Core.GateRowsData.BicliqueRectangle2490
import Draft.Core.GateRowsData.BicliqueRectangle2502
import Draft.Core.GateRowsData.BicliqueRectangle2510
import Draft.Core.GateRowsData.BicliqueRectangle2639
import Draft.Core.GateRowsData.BicliqueRectangle2664
import Draft.Core.GateRowsData.BicliqueRectangle2722
import Draft.Core.GateRowsData.BicliqueRectangle2745
import Draft.Core.GateRowsData.BicliqueRectangle2749
import Draft.Core.GateRowsData.BicliqueRectangle2788
import Draft.Core.GateRowsData.BicliqueRectangle2789
import Draft.Core.GateRowsData.BicliqueRectangle2959
import Draft.Core.GateRowsData.BicliqueRectangle3356
import Draft.Core.GateRowsData.BicliqueRectangle3388

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels15

open K33_0Traces15 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r035433424,GateStar.Bank.r015030211,GateStar.Bank.r013501111,GateStar.Bank.r011203051,GateStar.Bank.r444033424,GateStar.Bank.r034443424,GateStar.Bank.r015030112,GateStar.Bank.r001113250,GateStar.Bank.r345303442,GateStar.Bank.r012131510,GateStar.Bank.r011123501,GateStar.Bank.r034453442,GateStar.Bank.r044434424,GateStar.Bank.r001123511,GateStar.Bank.r034443452,GateStar.Bank.r001113251,GateStar.Bank.r013051211,GateStar.Bank.r044434424,GateStar.Bank.r002113151,GateStar.Bank.r013111151,GateStar.Bank.r011113151,GateStar.Bank.r034434452,GateStar.Bank.r001131512,GateStar.Bank.r001113251,GateStar.Bank.r001131215,GateStar.Bank.r044434523,GateStar.Bank.r035443442,GateStar.Bank.r001123151,GateStar.Bank.r001131521,GateStar.Bank.r001113152,GateStar.Bank.r001131125,GateStar.Bank.r123300121,GateStar.Bank.r045303544,GateStar.Bank.r045303454,GateStar.Bank.r034350445,GateStar.Bank.r013311112,GateStar.Bank.r023311102,GateStar.Bank.r045303454,GateStar.Bank.r012103231,GateStar.Bank.r034404553,GateStar.Bank.r013231211,GateStar.Bank.r034450445,GateStar.Bank.r013231112,GateStar.Bank.r013131221,GateStar.Bank.r034450445,GateStar.Bank.r013131212,GateStar.Bank.r044404454,GateStar.Bank.r012131213,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels15
