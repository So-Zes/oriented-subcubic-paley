module

public import Draft.Core.GateRowsData.K33_1Traces20
public import Draft.Core.GateRowsData.BicliqueRectangle195
public import Draft.Core.GateRowsData.BicliqueRectangle196
public import Draft.Core.GateRowsData.BicliqueRectangle202
public import Draft.Core.GateRowsData.BicliqueRectangle276
public import Draft.Core.GateRowsData.BicliqueRectangle284
public import Draft.Core.GateRowsData.BicliqueRectangle295
public import Draft.Core.GateRowsData.BicliqueRectangle305
public import Draft.Core.GateRowsData.BicliqueRectangle311
public import Draft.Core.GateRowsData.BicliqueRectangle427
public import Draft.Core.GateRowsData.BicliqueRectangle479
public import Draft.Core.GateRowsData.BicliqueRectangle518
public import Draft.Core.GateRowsData.BicliqueRectangle519
public import Draft.Core.GateRowsData.BicliqueRectangle736
public import Draft.Core.GateRowsData.BicliqueRectangle753
public import Draft.Core.GateRowsData.BicliqueRectangle771
public import Draft.Core.GateRowsData.BicliqueRectangle875
public import Draft.Core.GateRowsData.BicliqueRectangle1160
public import Draft.Core.GateRowsData.BicliqueRectangle1348
public import Draft.Core.GateRowsData.BicliqueRectangle1349
public import Draft.Core.GateRowsData.BicliqueRectangle1362
public import Draft.Core.GateRowsData.BicliqueRectangle1431
public import Draft.Core.GateRowsData.BicliqueRectangle1432
public import Draft.Core.GateRowsData.BicliqueRectangle1435
public import Draft.Core.GateRowsData.BicliqueRectangle1663
public import Draft.Core.GateRowsData.BicliqueRectangle1797
public import Draft.Core.GateRowsData.BicliqueRectangle1998
public import Draft.Core.GateRowsData.BicliqueRectangle2154
public import Draft.Core.GateRowsData.BicliqueRectangle2219
public import Draft.Core.GateRowsData.BicliqueRectangle2232
public import Draft.Core.GateRowsData.BicliqueRectangle2244
public import Draft.Core.GateRowsData.BicliqueRectangle2247
public import Draft.Core.GateRowsData.BicliqueRectangle2293
public import Draft.Core.GateRowsData.BicliqueRectangle2295
public import Draft.Core.GateRowsData.BicliqueRectangle2303
public import Draft.Core.GateRowsData.BicliqueRectangle2365
public import Draft.Core.GateRowsData.BicliqueRectangle2366
public import Draft.Core.GateRowsData.BicliqueRectangle2368
public import Draft.Core.GateRowsData.BicliqueRectangle2369
public import Draft.Core.GateRowsData.BicliqueRectangle2575
public import Draft.Core.GateRowsData.BicliqueRectangle2586
public import Draft.Core.GateRowsData.BicliqueRectangle2589
public import Draft.Core.GateRowsData.BicliqueRectangle2699
public import Draft.Core.GateRowsData.BicliqueRectangle2802
public import Draft.Core.GateRowsData.BicliqueRectangle2804
public import Draft.Core.GateRowsData.BicliqueRectangle3132
public import Draft.Core.GateRowsData.BicliqueRectangle3326
public import Draft.Core.GateRowsData.BicliqueRectangle3328

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels20

open K33_1Traces20 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013035112,GateStar.Bank.r023404435,GateStar.Bank.r011503321,GateStar.Bank.r024403435,GateStar.Bank.r035113111,GateStar.Bank.r001153231,GateStar.Bank.r034344250,GateStar.Bank.r001131253,GateStar.Bank.r011503321,GateStar.Bank.r011305123,GateStar.Bank.r011035213,GateStar.Bank.r023035111,GateStar.Bank.r011503312,GateStar.Bank.r011302513,GateStar.Bank.r001132153,GateStar.Bank.r014305120,GateStar.Bank.r011302540,GateStar.Bank.r345033214,GateStar.Bank.r034344214,GateStar.Bank.r035343214,GateStar.Bank.r011503420,GateStar.Bank.r345033241,GateStar.Bank.r002130154,GateStar.Bank.r002131450,GateStar.Bank.r001132450,GateStar.Bank.r002130451,GateStar.Bank.r001131451,GateStar.Bank.r045333214,GateStar.Bank.r002350141,GateStar.Bank.r023434414,GateStar.Bank.r023533414,GateStar.Bank.r034344241,GateStar.Bank.r001131154,GateStar.Bank.r001350142,GateStar.Bank.r001053241,GateStar.Bank.r001231450,GateStar.Bank.r035343241,GateStar.Bank.r045333241,GateStar.Bank.r023334514,GateStar.Bank.r001053142,GateStar.Bank.r034344223,GateStar.Bank.r044334223,GateStar.Bank.r001350151,GateStar.Bank.r001053151,GateStar.Bank.r135003211,GateStar.Bank.r024303544,GateStar.Bank.r024303454,GateStar.Bank.r013305121,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels20
