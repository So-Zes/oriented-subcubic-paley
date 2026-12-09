module

public import Draft.Core.GateRowsData.K33_0Traces20
public import Draft.Core.GateRowsData.BicliqueRectangle8
public import Draft.Core.GateRowsData.BicliqueRectangle86
public import Draft.Core.GateRowsData.BicliqueRectangle379
public import Draft.Core.GateRowsData.BicliqueRectangle420
public import Draft.Core.GateRowsData.BicliqueRectangle472
public import Draft.Core.GateRowsData.BicliqueRectangle501
public import Draft.Core.GateRowsData.BicliqueRectangle993
public import Draft.Core.GateRowsData.BicliqueRectangle996
public import Draft.Core.GateRowsData.BicliqueRectangle998
public import Draft.Core.GateRowsData.BicliqueRectangle1035
public import Draft.Core.GateRowsData.BicliqueRectangle1237
public import Draft.Core.GateRowsData.BicliqueRectangle1300
public import Draft.Core.GateRowsData.BicliqueRectangle1680
public import Draft.Core.GateRowsData.BicliqueRectangle1701
public import Draft.Core.GateRowsData.BicliqueRectangle1706
public import Draft.Core.GateRowsData.BicliqueRectangle1748
public import Draft.Core.GateRowsData.BicliqueRectangle1754
public import Draft.Core.GateRowsData.BicliqueRectangle1755
public import Draft.Core.GateRowsData.BicliqueRectangle1759
public import Draft.Core.GateRowsData.BicliqueRectangle1784
public import Draft.Core.GateRowsData.BicliqueRectangle1960
public import Draft.Core.GateRowsData.BicliqueRectangle1965
public import Draft.Core.GateRowsData.BicliqueRectangle1984
public import Draft.Core.GateRowsData.BicliqueRectangle2358
public import Draft.Core.GateRowsData.BicliqueRectangle2360
public import Draft.Core.GateRowsData.BicliqueRectangle2417
public import Draft.Core.GateRowsData.BicliqueRectangle2469
public import Draft.Core.GateRowsData.BicliqueRectangle2484
public import Draft.Core.GateRowsData.BicliqueRectangle2499
public import Draft.Core.GateRowsData.BicliqueRectangle2508
public import Draft.Core.GateRowsData.BicliqueRectangle2559
public import Draft.Core.GateRowsData.BicliqueRectangle2568
public import Draft.Core.GateRowsData.BicliqueRectangle2611
public import Draft.Core.GateRowsData.BicliqueRectangle2662
public import Draft.Core.GateRowsData.BicliqueRectangle2679
public import Draft.Core.GateRowsData.BicliqueRectangle2727
public import Draft.Core.GateRowsData.BicliqueRectangle2747
public import Draft.Core.GateRowsData.BicliqueRectangle2902
public import Draft.Core.GateRowsData.BicliqueRectangle3186
public import Draft.Core.GateRowsData.BicliqueRectangle3188
public import Draft.Core.GateRowsData.BicliqueRectangle3189
public import Draft.Core.GateRowsData.BicliqueRectangle3208
public import Draft.Core.GateRowsData.BicliqueRectangle3379
public import Draft.Core.GateRowsData.BicliqueRectangle3381
public import Draft.Core.GateRowsData.BicliqueRectangle3383

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels20

open K33_0Traces20 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001150421,GateStar.Bank.r001240511,GateStar.Bank.r145333442,GateStar.Bank.r001140521,GateStar.Bank.r001014152,GateStar.Bank.r001041125,GateStar.Bank.r355033414,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r144303544,GateStar.Bank.r355303144,GateStar.Bank.r144303454,GateStar.Bank.r355303441,GateStar.Bank.r013140111,GateStar.Bank.r034341454,GateStar.Bank.r013240111,GateStar.Bank.r004131111,GateStar.Bank.r004131211,GateStar.Bank.r034443414,GateStar.Bank.r013111411,GateStar.Bank.r034453414,GateStar.Bank.r004231111,GateStar.Bank.r034543414,GateStar.Bank.r034341544,GateStar.Bank.r035353414,GateStar.Bank.r004131121,GateStar.Bank.r035443414,GateStar.Bank.r035533414,GateStar.Bank.r034354451,GateStar.Bank.r013111141,GateStar.Bank.r034441454,GateStar.Bank.r013141121,GateStar.Bank.r013202141,GateStar.Bank.r013141112,GateStar.Bank.r001231214,GateStar.Bank.r013111141,GateStar.Bank.r034441454,GateStar.Bank.r034444451,GateStar.Bank.r014131111,GateStar.Bank.r014131211,GateStar.Bank.r011113141,GateStar.Bank.r044414444,GateStar.Bank.r044434451,GateStar.Bank.r014231111,GateStar.Bank.r011213141,GateStar.Bank.r013041212,GateStar.Bank.r013141112,GateStar.Bank.r034534451,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels20
