module

public import Draft.Core.GateRowsData.K33_0Traces16
public import Draft.Core.GateRowsData.BicliqueRectangle261
public import Draft.Core.GateRowsData.BicliqueRectangle263
public import Draft.Core.GateRowsData.BicliqueRectangle310
public import Draft.Core.GateRowsData.BicliqueRectangle470
public import Draft.Core.GateRowsData.BicliqueRectangle472
public import Draft.Core.GateRowsData.BicliqueRectangle571
public import Draft.Core.GateRowsData.BicliqueRectangle578
public import Draft.Core.GateRowsData.BicliqueRectangle717
public import Draft.Core.GateRowsData.BicliqueRectangle719
public import Draft.Core.GateRowsData.BicliqueRectangle723
public import Draft.Core.GateRowsData.BicliqueRectangle793
public import Draft.Core.GateRowsData.BicliqueRectangle987
public import Draft.Core.GateRowsData.BicliqueRectangle1035
public import Draft.Core.GateRowsData.BicliqueRectangle1073
public import Draft.Core.GateRowsData.BicliqueRectangle1260
public import Draft.Core.GateRowsData.BicliqueRectangle1261
public import Draft.Core.GateRowsData.BicliqueRectangle1300
public import Draft.Core.GateRowsData.BicliqueRectangle1536
public import Draft.Core.GateRowsData.BicliqueRectangle1633
public import Draft.Core.GateRowsData.BicliqueRectangle1680
public import Draft.Core.GateRowsData.BicliqueRectangle1716
public import Draft.Core.GateRowsData.BicliqueRectangle1754
public import Draft.Core.GateRowsData.BicliqueRectangle1759
public import Draft.Core.GateRowsData.BicliqueRectangle1773
public import Draft.Core.GateRowsData.BicliqueRectangle1857
public import Draft.Core.GateRowsData.BicliqueRectangle1861
public import Draft.Core.GateRowsData.BicliqueRectangle1963
public import Draft.Core.GateRowsData.BicliqueRectangle1984
public import Draft.Core.GateRowsData.BicliqueRectangle2427
public import Draft.Core.GateRowsData.BicliqueRectangle2435
public import Draft.Core.GateRowsData.BicliqueRectangle2559
public import Draft.Core.GateRowsData.BicliqueRectangle2563
public import Draft.Core.GateRowsData.BicliqueRectangle2568
public import Draft.Core.GateRowsData.BicliqueRectangle2571
public import Draft.Core.GateRowsData.BicliqueRectangle2658
public import Draft.Core.GateRowsData.BicliqueRectangle2668
public import Draft.Core.GateRowsData.BicliqueRectangle2679
public import Draft.Core.GateRowsData.BicliqueRectangle2689
public import Draft.Core.GateRowsData.BicliqueRectangle2723
public import Draft.Core.GateRowsData.BicliqueRectangle2725
public import Draft.Core.GateRowsData.BicliqueRectangle3188
public import Draft.Core.GateRowsData.BicliqueRectangle3367
public import Draft.Core.GateRowsData.BicliqueRectangle3369
public import Draft.Core.GateRowsData.BicliqueRectangle3377
public import Draft.Core.GateRowsData.BicliqueRectangle3381
public import Draft.Core.GateRowsData.BicliqueRectangle3383

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels16

open K33_0Traces16 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013231112,GateStar.Bank.r012113231,GateStar.Bank.r013131122,GateStar.Bank.r013131122,GateStar.Bank.r044404553,GateStar.Bank.r035450444,GateStar.Bank.r034540445,GateStar.Bank.r035440544,GateStar.Bank.r011123231,GateStar.Bank.r034413535,GateStar.Bank.r004120231,GateStar.Bank.r355303144,GateStar.Bank.r004231111,GateStar.Bank.r035533414,GateStar.Bank.r345330154,GateStar.Bank.r002013421,GateStar.Bank.r013401112,GateStar.Bank.r002140213,GateStar.Bank.r144303454,GateStar.Bank.r034543414,GateStar.Bank.r345330514,GateStar.Bank.r013401202,GateStar.Bank.r355303441,GateStar.Bank.r044413535,GateStar.Bank.r012401123,GateStar.Bank.r013202141,GateStar.Bank.r014231111,GateStar.Bank.r002123411,GateStar.Bank.r034543451,GateStar.Bank.r002113241,GateStar.Bank.r013041212,GateStar.Bank.r014131121,GateStar.Bank.r002123411,GateStar.Bank.r013141112,GateStar.Bank.r011213141,GateStar.Bank.r034534451,GateStar.Bank.r034431545,GateStar.Bank.r001123421,GateStar.Bank.r001231214,GateStar.Bank.r011123402,GateStar.Bank.r035543441,GateStar.Bank.r002123141,GateStar.Bank.r001132421,GateStar.Bank.r001123412,GateStar.Bank.r001231124,GateStar.Bank.r005110231,GateStar.Bank.r345330244,GateStar.Bank.r002013511,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels16
