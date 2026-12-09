module

public import Draft.Core.GateRowsData.K33_0Traces26
public import Draft.Core.GateRowsData.BicliqueRectangle29
public import Draft.Core.GateRowsData.BicliqueRectangle33
public import Draft.Core.GateRowsData.BicliqueRectangle111
public import Draft.Core.GateRowsData.BicliqueRectangle180
public import Draft.Core.GateRowsData.BicliqueRectangle251
public import Draft.Core.GateRowsData.BicliqueRectangle266
public import Draft.Core.GateRowsData.BicliqueRectangle271
public import Draft.Core.GateRowsData.BicliqueRectangle279
public import Draft.Core.GateRowsData.BicliqueRectangle313
public import Draft.Core.GateRowsData.BicliqueRectangle335
public import Draft.Core.GateRowsData.BicliqueRectangle469
public import Draft.Core.GateRowsData.BicliqueRectangle480
public import Draft.Core.GateRowsData.BicliqueRectangle578
public import Draft.Core.GateRowsData.BicliqueRectangle712
public import Draft.Core.GateRowsData.BicliqueRectangle808
public import Draft.Core.GateRowsData.BicliqueRectangle910
public import Draft.Core.GateRowsData.BicliqueRectangle1240
public import Draft.Core.GateRowsData.BicliqueRectangle1309
public import Draft.Core.GateRowsData.BicliqueRectangle1314
public import Draft.Core.GateRowsData.BicliqueRectangle1618
public import Draft.Core.GateRowsData.BicliqueRectangle1699
public import Draft.Core.GateRowsData.BicliqueRectangle1704
public import Draft.Core.GateRowsData.BicliqueRectangle2276
public import Draft.Core.GateRowsData.BicliqueRectangle2378
public import Draft.Core.GateRowsData.BicliqueRectangle2403
public import Draft.Core.GateRowsData.BicliqueRectangle2448
public import Draft.Core.GateRowsData.BicliqueRectangle2451
public import Draft.Core.GateRowsData.BicliqueRectangle2455
public import Draft.Core.GateRowsData.BicliqueRectangle2486
public import Draft.Core.GateRowsData.BicliqueRectangle2510
public import Draft.Core.GateRowsData.BicliqueRectangle2570
public import Draft.Core.GateRowsData.BicliqueRectangle2593
public import Draft.Core.GateRowsData.BicliqueRectangle2639
public import Draft.Core.GateRowsData.BicliqueRectangle2664
public import Draft.Core.GateRowsData.BicliqueRectangle2745
public import Draft.Core.GateRowsData.BicliqueRectangle3001
public import Draft.Core.GateRowsData.BicliqueRectangle3003
public import Draft.Core.GateRowsData.BicliqueRectangle3018
public import Draft.Core.GateRowsData.BicliqueRectangle3040
public import Draft.Core.GateRowsData.BicliqueRectangle3332
public import Draft.Core.GateRowsData.BicliqueRectangle3334
public import Draft.Core.GateRowsData.BicliqueRectangle3350
public import Draft.Core.GateRowsData.BicliqueRectangle3356
public import Draft.Core.GateRowsData.BicliqueRectangle3369
public import Draft.Core.GateRowsData.BicliqueRectangle3375
public import Draft.Core.GateRowsData.BicliqueRectangle3388

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels26

open K33_0Traces26 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001015151,GateStar.Bank.r001051115,GateStar.Bank.r345033424,GateStar.Bank.r345033442,GateStar.Bank.r345303244,GateStar.Bank.r444033424,GateStar.Bank.r345303442,GateStar.Bank.r345330244,GateStar.Bank.r345330424,GateStar.Bank.r011301151,GateStar.Bank.r034353424,GateStar.Bank.r034434424,GateStar.Bank.r034443424,GateStar.Bank.r002013511,GateStar.Bank.r035343424,GateStar.Bank.r035433424,GateStar.Bank.r012310151,GateStar.Bank.r011301125,GateStar.Bank.r034453442,GateStar.Bank.r013111151,GateStar.Bank.r001131215,GateStar.Bank.r034543442,GateStar.Bank.r001231115,GateStar.Bank.r013051211,GateStar.Bank.r013111151,GateStar.Bank.r034434452,GateStar.Bank.r044434424,GateStar.Bank.r011113151,GateStar.Bank.r002113151,GateStar.Bank.r001132511,GateStar.Bank.r001231115,GateStar.Bank.r001123511,GateStar.Bank.r034344542,GateStar.Bank.r035443442,GateStar.Bank.r001131125,GateStar.Bank.r001231511,GateStar.Bank.r034434542,GateStar.Bank.r001123151,GateStar.Bank.r133335424,GateStar.Bank.r133344424,GateStar.Bank.r133335442,GateStar.Bank.r004011511,GateStar.Bank.r133434442,GateStar.Bank.r001041511,GateStar.Bank.r001140115,GateStar.Bank.r001014511,GateStar.Bank.r024000511,GateStar.Bank.r002140511,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels26
