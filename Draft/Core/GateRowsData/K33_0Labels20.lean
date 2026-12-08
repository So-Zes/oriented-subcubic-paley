import Draft.Core.GateRowsData.K33_0Traces20
import Draft.Core.GateRowsData.BicliqueRectangle8
import Draft.Core.GateRowsData.BicliqueRectangle86
import Draft.Core.GateRowsData.BicliqueRectangle379
import Draft.Core.GateRowsData.BicliqueRectangle420
import Draft.Core.GateRowsData.BicliqueRectangle472
import Draft.Core.GateRowsData.BicliqueRectangle501
import Draft.Core.GateRowsData.BicliqueRectangle993
import Draft.Core.GateRowsData.BicliqueRectangle996
import Draft.Core.GateRowsData.BicliqueRectangle998
import Draft.Core.GateRowsData.BicliqueRectangle1035
import Draft.Core.GateRowsData.BicliqueRectangle1237
import Draft.Core.GateRowsData.BicliqueRectangle1300
import Draft.Core.GateRowsData.BicliqueRectangle1680
import Draft.Core.GateRowsData.BicliqueRectangle1701
import Draft.Core.GateRowsData.BicliqueRectangle1706
import Draft.Core.GateRowsData.BicliqueRectangle1748
import Draft.Core.GateRowsData.BicliqueRectangle1754
import Draft.Core.GateRowsData.BicliqueRectangle1755
import Draft.Core.GateRowsData.BicliqueRectangle1759
import Draft.Core.GateRowsData.BicliqueRectangle1784
import Draft.Core.GateRowsData.BicliqueRectangle1960
import Draft.Core.GateRowsData.BicliqueRectangle1965
import Draft.Core.GateRowsData.BicliqueRectangle1984
import Draft.Core.GateRowsData.BicliqueRectangle2358
import Draft.Core.GateRowsData.BicliqueRectangle2360
import Draft.Core.GateRowsData.BicliqueRectangle2417
import Draft.Core.GateRowsData.BicliqueRectangle2469
import Draft.Core.GateRowsData.BicliqueRectangle2484
import Draft.Core.GateRowsData.BicliqueRectangle2499
import Draft.Core.GateRowsData.BicliqueRectangle2508
import Draft.Core.GateRowsData.BicliqueRectangle2559
import Draft.Core.GateRowsData.BicliqueRectangle2568
import Draft.Core.GateRowsData.BicliqueRectangle2611
import Draft.Core.GateRowsData.BicliqueRectangle2662
import Draft.Core.GateRowsData.BicliqueRectangle2679
import Draft.Core.GateRowsData.BicliqueRectangle2727
import Draft.Core.GateRowsData.BicliqueRectangle2747
import Draft.Core.GateRowsData.BicliqueRectangle2902
import Draft.Core.GateRowsData.BicliqueRectangle3186
import Draft.Core.GateRowsData.BicliqueRectangle3188
import Draft.Core.GateRowsData.BicliqueRectangle3189
import Draft.Core.GateRowsData.BicliqueRectangle3208
import Draft.Core.GateRowsData.BicliqueRectangle3379
import Draft.Core.GateRowsData.BicliqueRectangle3381
import Draft.Core.GateRowsData.BicliqueRectangle3383

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels20

open K33_0Traces20 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001150421,GateStar.Bank.r001240511,GateStar.Bank.r145333442,GateStar.Bank.r001140521,GateStar.Bank.r001014152,GateStar.Bank.r001041125,GateStar.Bank.r355033414,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r144303544,GateStar.Bank.r355303144,GateStar.Bank.r144303454,GateStar.Bank.r355303441,GateStar.Bank.r013140111,GateStar.Bank.r034341454,GateStar.Bank.r013240111,GateStar.Bank.r004131111,GateStar.Bank.r004131211,GateStar.Bank.r034443414,GateStar.Bank.r013111411,GateStar.Bank.r034453414,GateStar.Bank.r004231111,GateStar.Bank.r034543414,GateStar.Bank.r034341544,GateStar.Bank.r035353414,GateStar.Bank.r004131121,GateStar.Bank.r035443414,GateStar.Bank.r035533414,GateStar.Bank.r034354451,GateStar.Bank.r013111141,GateStar.Bank.r034441454,GateStar.Bank.r013141121,GateStar.Bank.r013202141,GateStar.Bank.r013141112,GateStar.Bank.r001231214,GateStar.Bank.r013111141,GateStar.Bank.r034441454,GateStar.Bank.r034444451,GateStar.Bank.r014131111,GateStar.Bank.r014131211,GateStar.Bank.r011113141,GateStar.Bank.r044414444,GateStar.Bank.r044434451,GateStar.Bank.r014231111,GateStar.Bank.r011213141,GateStar.Bank.r013041212,GateStar.Bank.r013141112,GateStar.Bank.r034534451,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels20
