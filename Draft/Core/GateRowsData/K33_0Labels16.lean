import Draft.Core.GateRowsData.K33_0Traces16
import Draft.Core.GateRowsData.BicliqueRectangle261
import Draft.Core.GateRowsData.BicliqueRectangle263
import Draft.Core.GateRowsData.BicliqueRectangle310
import Draft.Core.GateRowsData.BicliqueRectangle470
import Draft.Core.GateRowsData.BicliqueRectangle472
import Draft.Core.GateRowsData.BicliqueRectangle571
import Draft.Core.GateRowsData.BicliqueRectangle578
import Draft.Core.GateRowsData.BicliqueRectangle717
import Draft.Core.GateRowsData.BicliqueRectangle719
import Draft.Core.GateRowsData.BicliqueRectangle723
import Draft.Core.GateRowsData.BicliqueRectangle793
import Draft.Core.GateRowsData.BicliqueRectangle987
import Draft.Core.GateRowsData.BicliqueRectangle1035
import Draft.Core.GateRowsData.BicliqueRectangle1073
import Draft.Core.GateRowsData.BicliqueRectangle1260
import Draft.Core.GateRowsData.BicliqueRectangle1261
import Draft.Core.GateRowsData.BicliqueRectangle1300
import Draft.Core.GateRowsData.BicliqueRectangle1536
import Draft.Core.GateRowsData.BicliqueRectangle1633
import Draft.Core.GateRowsData.BicliqueRectangle1680
import Draft.Core.GateRowsData.BicliqueRectangle1716
import Draft.Core.GateRowsData.BicliqueRectangle1754
import Draft.Core.GateRowsData.BicliqueRectangle1759
import Draft.Core.GateRowsData.BicliqueRectangle1773
import Draft.Core.GateRowsData.BicliqueRectangle1857
import Draft.Core.GateRowsData.BicliqueRectangle1861
import Draft.Core.GateRowsData.BicliqueRectangle1963
import Draft.Core.GateRowsData.BicliqueRectangle1984
import Draft.Core.GateRowsData.BicliqueRectangle2427
import Draft.Core.GateRowsData.BicliqueRectangle2435
import Draft.Core.GateRowsData.BicliqueRectangle2559
import Draft.Core.GateRowsData.BicliqueRectangle2563
import Draft.Core.GateRowsData.BicliqueRectangle2568
import Draft.Core.GateRowsData.BicliqueRectangle2571
import Draft.Core.GateRowsData.BicliqueRectangle2658
import Draft.Core.GateRowsData.BicliqueRectangle2668
import Draft.Core.GateRowsData.BicliqueRectangle2679
import Draft.Core.GateRowsData.BicliqueRectangle2689
import Draft.Core.GateRowsData.BicliqueRectangle2723
import Draft.Core.GateRowsData.BicliqueRectangle2725
import Draft.Core.GateRowsData.BicliqueRectangle3188
import Draft.Core.GateRowsData.BicliqueRectangle3367
import Draft.Core.GateRowsData.BicliqueRectangle3369
import Draft.Core.GateRowsData.BicliqueRectangle3377
import Draft.Core.GateRowsData.BicliqueRectangle3381
import Draft.Core.GateRowsData.BicliqueRectangle3383

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels16

open K33_0Traces16 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013231112,GateStar.Bank.r012113231,GateStar.Bank.r013131122,GateStar.Bank.r013131122,GateStar.Bank.r044404553,GateStar.Bank.r035450444,GateStar.Bank.r034540445,GateStar.Bank.r035440544,GateStar.Bank.r011123231,GateStar.Bank.r034413535,GateStar.Bank.r004120231,GateStar.Bank.r355303144,GateStar.Bank.r004231111,GateStar.Bank.r035533414,GateStar.Bank.r345330154,GateStar.Bank.r002013421,GateStar.Bank.r013401112,GateStar.Bank.r002140213,GateStar.Bank.r144303454,GateStar.Bank.r034543414,GateStar.Bank.r345330514,GateStar.Bank.r013401202,GateStar.Bank.r355303441,GateStar.Bank.r044413535,GateStar.Bank.r012401123,GateStar.Bank.r013202141,GateStar.Bank.r014231111,GateStar.Bank.r002123411,GateStar.Bank.r034543451,GateStar.Bank.r002113241,GateStar.Bank.r013041212,GateStar.Bank.r014131121,GateStar.Bank.r002123411,GateStar.Bank.r013141112,GateStar.Bank.r011213141,GateStar.Bank.r034534451,GateStar.Bank.r034431545,GateStar.Bank.r001123421,GateStar.Bank.r001231214,GateStar.Bank.r011123402,GateStar.Bank.r035543441,GateStar.Bank.r002123141,GateStar.Bank.r001132421,GateStar.Bank.r001123412,GateStar.Bank.r001231124,GateStar.Bank.r005110231,GateStar.Bank.r345330244,GateStar.Bank.r002013511,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels16
