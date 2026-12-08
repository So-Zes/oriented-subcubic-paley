import Draft.Core.GateRowsData.K33_0Traces2
import Draft.Core.GateRowsData.BicliqueRectangle69
import Draft.Core.GateRowsData.BicliqueRectangle238
import Draft.Core.GateRowsData.BicliqueRectangle255
import Draft.Core.GateRowsData.BicliqueRectangle265
import Draft.Core.GateRowsData.BicliqueRectangle347
import Draft.Core.GateRowsData.BicliqueRectangle568
import Draft.Core.GateRowsData.BicliqueRectangle577
import Draft.Core.GateRowsData.BicliqueRectangle578
import Draft.Core.GateRowsData.BicliqueRectangle732
import Draft.Core.GateRowsData.BicliqueRectangle737
import Draft.Core.GateRowsData.BicliqueRectangle974
import Draft.Core.GateRowsData.BicliqueRectangle1073
import Draft.Core.GateRowsData.BicliqueRectangle1076
import Draft.Core.GateRowsData.BicliqueRectangle1077
import Draft.Core.GateRowsData.BicliqueRectangle1079
import Draft.Core.GateRowsData.BicliqueRectangle1124
import Draft.Core.GateRowsData.BicliqueRectangle1167
import Draft.Core.GateRowsData.BicliqueRectangle1179
import Draft.Core.GateRowsData.BicliqueRectangle1218
import Draft.Core.GateRowsData.BicliqueRectangle1295
import Draft.Core.GateRowsData.BicliqueRectangle1314
import Draft.Core.GateRowsData.BicliqueRectangle1322
import Draft.Core.GateRowsData.BicliqueRectangle1505
import Draft.Core.GateRowsData.BicliqueRectangle1601
import Draft.Core.GateRowsData.BicliqueRectangle1766
import Draft.Core.GateRowsData.BicliqueRectangle1865
import Draft.Core.GateRowsData.BicliqueRectangle1912
import Draft.Core.GateRowsData.BicliqueRectangle1985
import Draft.Core.GateRowsData.BicliqueRectangle2091
import Draft.Core.GateRowsData.BicliqueRectangle2210
import Draft.Core.GateRowsData.BicliqueRectangle2211
import Draft.Core.GateRowsData.BicliqueRectangle2374
import Draft.Core.GateRowsData.BicliqueRectangle2384
import Draft.Core.GateRowsData.BicliqueRectangle2385
import Draft.Core.GateRowsData.BicliqueRectangle2403
import Draft.Core.GateRowsData.BicliqueRectangle2420
import Draft.Core.GateRowsData.BicliqueRectangle2422
import Draft.Core.GateRowsData.BicliqueRectangle2448
import Draft.Core.GateRowsData.BicliqueRectangle2452
import Draft.Core.GateRowsData.BicliqueRectangle2485
import Draft.Core.GateRowsData.BicliqueRectangle2486
import Draft.Core.GateRowsData.BicliqueRectangle2492
import Draft.Core.GateRowsData.BicliqueRectangle2518
import Draft.Core.GateRowsData.BicliqueRectangle2608
import Draft.Core.GateRowsData.BicliqueRectangle2789
import Draft.Core.GateRowsData.BicliqueRectangle2945

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels2

open K33_0Traces2 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r034443415,GateStar.Bank.r002130214,GateStar.Bank.r012031420,GateStar.Bank.r004110232,GateStar.Bank.r014302120,GateStar.Bank.r013402111,GateStar.Bank.r001140223,GateStar.Bank.r011203420,GateStar.Bank.r001123240,GateStar.Bank.r034434514,GateStar.Bank.r002013412,GateStar.Bank.r034344514,GateStar.Bank.r034443514,GateStar.Bank.r002130124,GateStar.Bank.r005130120,GateStar.Bank.r005130111,GateStar.Bank.r001023510,GateStar.Bank.r005130111,GateStar.Bank.r002013510,GateStar.Bank.r015300111,GateStar.Bank.r011103150,GateStar.Bank.r005131210,GateStar.Bank.r005110231,GateStar.Bank.r012301150,GateStar.Bank.r013501111,GateStar.Bank.r001123510,GateStar.Bank.r011103520,GateStar.Bank.r001113250,GateStar.Bank.r034434424,GateStar.Bank.r002013511,GateStar.Bank.r011301151,GateStar.Bank.r034443424,GateStar.Bank.r034353424,GateStar.Bank.r011013502,GateStar.Bank.r011301250,GateStar.Bank.r011103052,GateStar.Bank.r034350454,GateStar.Bank.r034350445,GateStar.Bank.r013230112,GateStar.Bank.r045303544,GateStar.Bank.r034404454,GateStar.Bank.r023311102,GateStar.Bank.r013230112,GateStar.Bank.r023311201,GateStar.Bank.r034404553,GateStar.Bank.r035350444,GateStar.Bank.r123030112,GateStar.Bank.r034503454,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels2
