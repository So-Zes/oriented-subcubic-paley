module

public import Draft.Core.GateRowsData.K33_0Traces32
public import Draft.Core.GateRowsData.BicliqueRectangle74
public import Draft.Core.GateRowsData.BicliqueRectangle76
public import Draft.Core.GateRowsData.BicliqueRectangle86
public import Draft.Core.GateRowsData.BicliqueRectangle117
public import Draft.Core.GateRowsData.BicliqueRectangle120
public import Draft.Core.GateRowsData.BicliqueRectangle261
public import Draft.Core.GateRowsData.BicliqueRectangle306
public import Draft.Core.GateRowsData.BicliqueRectangle310
public import Draft.Core.GateRowsData.BicliqueRectangle329
public import Draft.Core.GateRowsData.BicliqueRectangle379
public import Draft.Core.GateRowsData.BicliqueRectangle438
public import Draft.Core.GateRowsData.BicliqueRectangle470
public import Draft.Core.GateRowsData.BicliqueRectangle498
public import Draft.Core.GateRowsData.BicliqueRectangle501
public import Draft.Core.GateRowsData.BicliqueRectangle504
public import Draft.Core.GateRowsData.BicliqueRectangle568
public import Draft.Core.GateRowsData.BicliqueRectangle708
public import Draft.Core.GateRowsData.BicliqueRectangle732
public import Draft.Core.GateRowsData.BicliqueRectangle1142
public import Draft.Core.GateRowsData.BicliqueRectangle1238
public import Draft.Core.GateRowsData.BicliqueRectangle1250
public import Draft.Core.GateRowsData.BicliqueRectangle1340
public import Draft.Core.GateRowsData.BicliqueRectangle1343
public import Draft.Core.GateRowsData.BicliqueRectangle1439
public import Draft.Core.GateRowsData.BicliqueRectangle1451
public import Draft.Core.GateRowsData.BicliqueRectangle1490
public import Draft.Core.GateRowsData.BicliqueRectangle1582
public import Draft.Core.GateRowsData.BicliqueRectangle1937
public import Draft.Core.GateRowsData.BicliqueRectangle2374
public import Draft.Core.GateRowsData.BicliqueRectangle2418
public import Draft.Core.GateRowsData.BicliqueRectangle2452
public import Draft.Core.GateRowsData.BicliqueRectangle2492
public import Draft.Core.GateRowsData.BicliqueRectangle2500
public import Draft.Core.GateRowsData.BicliqueRectangle2513
public import Draft.Core.GateRowsData.BicliqueRectangle2560
public import Draft.Core.GateRowsData.BicliqueRectangle2572
public import Draft.Core.GateRowsData.BicliqueRectangle2646
public import Draft.Core.GateRowsData.BicliqueRectangle2666
public import Draft.Core.GateRowsData.BicliqueRectangle2719
public import Draft.Core.GateRowsData.BicliqueRectangle2858
public import Draft.Core.GateRowsData.BicliqueRectangle2894
public import Draft.Core.GateRowsData.BicliqueRectangle3021
public import Draft.Core.GateRowsData.BicliqueRectangle3056
public import Draft.Core.GateRowsData.BicliqueRectangle3210
public import Draft.Core.GateRowsData.BicliqueRectangle3336
public import Draft.Core.GateRowsData.BicliqueRectangle3357

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels32

open K33_0Traces32 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001042214,GateStar.Bank.r001240421,GateStar.Bank.r001240421,GateStar.Bank.r145333541,GateStar.Bank.r001240421,GateStar.Bank.r001024142,GateStar.Bank.r001042124,GateStar.Bank.r134334523,GateStar.Bank.r133344523,GateStar.Bank.r001140025,GateStar.Bank.r001250411,GateStar.Bank.r001140521,GateStar.Bank.r114000152,GateStar.Bank.r001240511,GateStar.Bank.r001024151,GateStar.Bank.r001041125,GateStar.Bank.r345033514,GateStar.Bank.r012300214,GateStar.Bank.r012030421,GateStar.Bank.r111003142,GateStar.Bank.r345303451,GateStar.Bank.r012003412,GateStar.Bank.r012003142,GateStar.Bank.r034344514,GateStar.Bank.r002130124,GateStar.Bank.r034434514,GateStar.Bank.r034443514,GateStar.Bank.r002013412,GateStar.Bank.r001230124,GateStar.Bank.r035433514,GateStar.Bank.r034354541,GateStar.Bank.r011302124,GateStar.Bank.r034453541,GateStar.Bank.r034444541,GateStar.Bank.r001132214,GateStar.Bank.r034543541,GateStar.Bank.r034534541,GateStar.Bank.r014032211,GateStar.Bank.r044344514,GateStar.Bank.r011023241,GateStar.Bank.r011113412,GateStar.Bank.r011113142,GateStar.Bank.r002113142,GateStar.Bank.r001132421,GateStar.Bank.r001231124,GateStar.Bank.r001123412,GateStar.Bank.r011302214,GateStar.Bank.r035443541,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels32
