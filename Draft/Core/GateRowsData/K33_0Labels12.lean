module

public import Draft.Core.GateRowsData.K33_0Traces12
public import Draft.Core.GateRowsData.BicliqueRectangle279
public import Draft.Core.GateRowsData.BicliqueRectangle298
public import Draft.Core.GateRowsData.BicliqueRectangle306
public import Draft.Core.GateRowsData.BicliqueRectangle313
public import Draft.Core.GateRowsData.BicliqueRectangle469
public import Draft.Core.GateRowsData.BicliqueRectangle475
public import Draft.Core.GateRowsData.BicliqueRectangle480
public import Draft.Core.GateRowsData.BicliqueRectangle1218
public import Draft.Core.GateRowsData.BicliqueRectangle1309
public import Draft.Core.GateRowsData.BicliqueRectangle1314
public import Draft.Core.GateRowsData.BicliqueRectangle1340
public import Draft.Core.GateRowsData.BicliqueRectangle1341
public import Draft.Core.GateRowsData.BicliqueRectangle1601
public import Draft.Core.GateRowsData.BicliqueRectangle1618
public import Draft.Core.GateRowsData.BicliqueRectangle1683
public import Draft.Core.GateRowsData.BicliqueRectangle1699
public import Draft.Core.GateRowsData.BicliqueRectangle1704
public import Draft.Core.GateRowsData.BicliqueRectangle1766
public import Draft.Core.GateRowsData.BicliqueRectangle1813
public import Draft.Core.GateRowsData.BicliqueRectangle1814
public import Draft.Core.GateRowsData.BicliqueRectangle1815
public import Draft.Core.GateRowsData.BicliqueRectangle2211
public import Draft.Core.GateRowsData.BicliqueRectangle2378
public import Draft.Core.GateRowsData.BicliqueRectangle2380
public import Draft.Core.GateRowsData.BicliqueRectangle2385
public import Draft.Core.GateRowsData.BicliqueRectangle2403
public import Draft.Core.GateRowsData.BicliqueRectangle2418
public import Draft.Core.GateRowsData.BicliqueRectangle2420
public import Draft.Core.GateRowsData.BicliqueRectangle2422
public import Draft.Core.GateRowsData.BicliqueRectangle2451
public import Draft.Core.GateRowsData.BicliqueRectangle2455
public import Draft.Core.GateRowsData.BicliqueRectangle2457
public import Draft.Core.GateRowsData.BicliqueRectangle2490
public import Draft.Core.GateRowsData.BicliqueRectangle2496
public import Draft.Core.GateRowsData.BicliqueRectangle2498
public import Draft.Core.GateRowsData.BicliqueRectangle2500
public import Draft.Core.GateRowsData.BicliqueRectangle2510
public import Draft.Core.GateRowsData.BicliqueRectangle2513
public import Draft.Core.GateRowsData.BicliqueRectangle2560
public import Draft.Core.GateRowsData.BicliqueRectangle2570
public import Draft.Core.GateRowsData.BicliqueRectangle2572
public import Draft.Core.GateRowsData.BicliqueRectangle2593
public import Draft.Core.GateRowsData.BicliqueRectangle2789
public import Draft.Core.GateRowsData.BicliqueRectangle2959
public import Draft.Core.GateRowsData.BicliqueRectangle3332
public import Draft.Core.GateRowsData.BicliqueRectangle3334

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels12

open K33_0Traces12 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013042112,GateStar.Bank.r001231412,GateStar.Bank.r034453541,GateStar.Bank.r034543541,GateStar.Bank.r034354541,GateStar.Bank.r034444541,GateStar.Bank.r034534541,GateStar.Bank.r011302124,GateStar.Bank.r001132214,GateStar.Bank.r034443551,GateStar.Bank.r034344551,GateStar.Bank.r034434551,GateStar.Bank.r012301150,GateStar.Bank.r011302150,GateStar.Bank.r345033424,GateStar.Bank.r011301151,GateStar.Bank.r035343424,GateStar.Bank.r011103520,GateStar.Bank.r345033442,GateStar.Bank.r034353424,GateStar.Bank.r013051211,GateStar.Bank.r001132511,GateStar.Bank.r001131512,GateStar.Bank.r034453442,GateStar.Bank.r034543442,GateStar.Bank.r012310151,GateStar.Bank.r013111151,GateStar.Bank.r001231115,GateStar.Bank.r011301125,GateStar.Bank.r001131215,GateStar.Bank.r034443452,GateStar.Bank.r011301125,GateStar.Bank.r034434452,GateStar.Bank.r001231511,GateStar.Bank.r034443542,GateStar.Bank.r034344542,GateStar.Bank.r034434542,GateStar.Bank.r034350454,GateStar.Bank.r013311111,GateStar.Bank.r013311121,GateStar.Bank.r034404454,GateStar.Bank.r123300121,GateStar.Bank.r013311112,GateStar.Bank.r034404553,GateStar.Bank.r013230112,GateStar.Bank.r034404454,GateStar.Bank.r023311201,GateStar.Bank.r045303544,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels12
