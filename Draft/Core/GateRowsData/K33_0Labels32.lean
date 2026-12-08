import Draft.Core.GateRowsData.K33_0Traces32
import Draft.Core.GateRowsData.BicliqueRectangle74
import Draft.Core.GateRowsData.BicliqueRectangle76
import Draft.Core.GateRowsData.BicliqueRectangle86
import Draft.Core.GateRowsData.BicliqueRectangle117
import Draft.Core.GateRowsData.BicliqueRectangle120
import Draft.Core.GateRowsData.BicliqueRectangle261
import Draft.Core.GateRowsData.BicliqueRectangle306
import Draft.Core.GateRowsData.BicliqueRectangle310
import Draft.Core.GateRowsData.BicliqueRectangle329
import Draft.Core.GateRowsData.BicliqueRectangle379
import Draft.Core.GateRowsData.BicliqueRectangle438
import Draft.Core.GateRowsData.BicliqueRectangle470
import Draft.Core.GateRowsData.BicliqueRectangle498
import Draft.Core.GateRowsData.BicliqueRectangle501
import Draft.Core.GateRowsData.BicliqueRectangle504
import Draft.Core.GateRowsData.BicliqueRectangle568
import Draft.Core.GateRowsData.BicliqueRectangle708
import Draft.Core.GateRowsData.BicliqueRectangle732
import Draft.Core.GateRowsData.BicliqueRectangle1142
import Draft.Core.GateRowsData.BicliqueRectangle1238
import Draft.Core.GateRowsData.BicliqueRectangle1250
import Draft.Core.GateRowsData.BicliqueRectangle1340
import Draft.Core.GateRowsData.BicliqueRectangle1343
import Draft.Core.GateRowsData.BicliqueRectangle1439
import Draft.Core.GateRowsData.BicliqueRectangle1451
import Draft.Core.GateRowsData.BicliqueRectangle1490
import Draft.Core.GateRowsData.BicliqueRectangle1582
import Draft.Core.GateRowsData.BicliqueRectangle1937
import Draft.Core.GateRowsData.BicliqueRectangle2374
import Draft.Core.GateRowsData.BicliqueRectangle2418
import Draft.Core.GateRowsData.BicliqueRectangle2452
import Draft.Core.GateRowsData.BicliqueRectangle2492
import Draft.Core.GateRowsData.BicliqueRectangle2500
import Draft.Core.GateRowsData.BicliqueRectangle2513
import Draft.Core.GateRowsData.BicliqueRectangle2560
import Draft.Core.GateRowsData.BicliqueRectangle2572
import Draft.Core.GateRowsData.BicliqueRectangle2646
import Draft.Core.GateRowsData.BicliqueRectangle2666
import Draft.Core.GateRowsData.BicliqueRectangle2719
import Draft.Core.GateRowsData.BicliqueRectangle2858
import Draft.Core.GateRowsData.BicliqueRectangle2894
import Draft.Core.GateRowsData.BicliqueRectangle3021
import Draft.Core.GateRowsData.BicliqueRectangle3056
import Draft.Core.GateRowsData.BicliqueRectangle3210
import Draft.Core.GateRowsData.BicliqueRectangle3336
import Draft.Core.GateRowsData.BicliqueRectangle3357

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels32

open K33_0Traces32 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001042214,GateStar.Bank.r001240421,GateStar.Bank.r001240421,GateStar.Bank.r145333541,GateStar.Bank.r001240421,GateStar.Bank.r001024142,GateStar.Bank.r001042124,GateStar.Bank.r134334523,GateStar.Bank.r133344523,GateStar.Bank.r001140025,GateStar.Bank.r001250411,GateStar.Bank.r001140521,GateStar.Bank.r114000152,GateStar.Bank.r001240511,GateStar.Bank.r001024151,GateStar.Bank.r001041125,GateStar.Bank.r345033514,GateStar.Bank.r012300214,GateStar.Bank.r012030421,GateStar.Bank.r111003142,GateStar.Bank.r345303451,GateStar.Bank.r012003412,GateStar.Bank.r012003142,GateStar.Bank.r034344514,GateStar.Bank.r002130124,GateStar.Bank.r034434514,GateStar.Bank.r034443514,GateStar.Bank.r002013412,GateStar.Bank.r001230124,GateStar.Bank.r035433514,GateStar.Bank.r034354541,GateStar.Bank.r011302124,GateStar.Bank.r034453541,GateStar.Bank.r034444541,GateStar.Bank.r001132214,GateStar.Bank.r034543541,GateStar.Bank.r034534541,GateStar.Bank.r014032211,GateStar.Bank.r044344514,GateStar.Bank.r011023241,GateStar.Bank.r011113412,GateStar.Bank.r011113142,GateStar.Bank.r002113142,GateStar.Bank.r001132421,GateStar.Bank.r001231124,GateStar.Bank.r001123412,GateStar.Bank.r011302214,GateStar.Bank.r035443541,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels32
