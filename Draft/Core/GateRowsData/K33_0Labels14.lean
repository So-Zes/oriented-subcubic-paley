module

public import Draft.Core.GateRowsData.K33_0Traces14
public import Draft.Core.GateRowsData.BicliqueRectangle235
public import Draft.Core.GateRowsData.BicliqueRectangle256
public import Draft.Core.GateRowsData.BicliqueRectangle263
public import Draft.Core.GateRowsData.BicliqueRectangle281
public import Draft.Core.GateRowsData.BicliqueRectangle290
public import Draft.Core.GateRowsData.BicliqueRectangle708
public import Draft.Core.GateRowsData.BicliqueRectangle717
public import Draft.Core.GateRowsData.BicliqueRectangle1079
public import Draft.Core.GateRowsData.BicliqueRectangle1142
public import Draft.Core.GateRowsData.BicliqueRectangle1145
public import Draft.Core.GateRowsData.BicliqueRectangle1237
public import Draft.Core.GateRowsData.BicliqueRectangle1238
public import Draft.Core.GateRowsData.BicliqueRectangle1250
public import Draft.Core.GateRowsData.BicliqueRectangle1300
public import Draft.Core.GateRowsData.BicliqueRectangle1302
public import Draft.Core.GateRowsData.BicliqueRectangle1502
public import Draft.Core.GateRowsData.BicliqueRectangle1563
public import Draft.Core.GateRowsData.BicliqueRectangle1701
public import Draft.Core.GateRowsData.BicliqueRectangle1755
public import Draft.Core.GateRowsData.BicliqueRectangle1937
public import Draft.Core.GateRowsData.BicliqueRectangle1960
public import Draft.Core.GateRowsData.BicliqueRectangle1961
public import Draft.Core.GateRowsData.BicliqueRectangle1963
public import Draft.Core.GateRowsData.BicliqueRectangle1965
public import Draft.Core.GateRowsData.BicliqueRectangle1979
public import Draft.Core.GateRowsData.BicliqueRectangle1984
public import Draft.Core.GateRowsData.BicliqueRectangle2426
public import Draft.Core.GateRowsData.BicliqueRectangle2433
public import Draft.Core.GateRowsData.BicliqueRectangle2448
public import Draft.Core.GateRowsData.BicliqueRectangle2469
public import Draft.Core.GateRowsData.BicliqueRectangle2499
public import Draft.Core.GateRowsData.BicliqueRectangle2508
public import Draft.Core.GateRowsData.BicliqueRectangle2511
public import Draft.Core.GateRowsData.BicliqueRectangle2665
public import Draft.Core.GateRowsData.BicliqueRectangle2669
public import Draft.Core.GateRowsData.BicliqueRectangle2719
public import Draft.Core.GateRowsData.BicliqueRectangle2725
public import Draft.Core.GateRowsData.BicliqueRectangle2727
public import Draft.Core.GateRowsData.BicliqueRectangle2747
public import Draft.Core.GateRowsData.BicliqueRectangle2856
public import Draft.Core.GateRowsData.BicliqueRectangle3092
public import Draft.Core.GateRowsData.BicliqueRectangle3189
public import Draft.Core.GateRowsData.BicliqueRectangle3350
public import Draft.Core.GateRowsData.BicliqueRectangle3360

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels14

open K33_0Traces14 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r034413454,GateStar.Bank.r014230012,GateStar.Bank.r144303544,GateStar.Bank.r034453414,GateStar.Bank.r345303541,GateStar.Bank.r044413535,GateStar.Bank.r014131111,GateStar.Bank.r014131211,GateStar.Bank.r014131121,GateStar.Bank.r034453451,GateStar.Bank.r014131112,GateStar.Bank.r001123421,GateStar.Bank.r014131111,GateStar.Bank.r014131211,GateStar.Bank.r014231111,GateStar.Bank.r013111141,GateStar.Bank.r034441454,GateStar.Bank.r011113141,GateStar.Bank.r044414444,GateStar.Bank.r011213141,GateStar.Bank.r034444451,GateStar.Bank.r044434451,GateStar.Bank.r034431455,GateStar.Bank.r014131112,GateStar.Bank.r002113241,GateStar.Bank.r013141121,GateStar.Bank.r044434451,GateStar.Bank.r012031214,GateStar.Bank.r012131420,GateStar.Bank.r134344550,GateStar.Bank.r035453441,GateStar.Bank.r011213411,GateStar.Bank.r055433414,GateStar.Bank.r035443451,GateStar.Bank.r001123241,GateStar.Bank.r014032211,GateStar.Bank.r011113412,GateStar.Bank.r002113142,GateStar.Bank.r044344514,GateStar.Bank.r011113142,GateStar.Bank.r011023241,GateStar.Bank.r001131422,GateStar.Bank.r001113242,GateStar.Bank.r001131224,GateStar.Bank.r005131210,GateStar.Bank.r011023501,GateStar.Bank.r345303244,GateStar.Bank.r034434424,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels14
