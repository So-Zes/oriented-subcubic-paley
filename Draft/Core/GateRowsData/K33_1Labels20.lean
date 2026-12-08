import Draft.Core.GateRowsData.K33_1Traces20
import Draft.Core.GateRowsData.BicliqueRectangle195
import Draft.Core.GateRowsData.BicliqueRectangle196
import Draft.Core.GateRowsData.BicliqueRectangle202
import Draft.Core.GateRowsData.BicliqueRectangle276
import Draft.Core.GateRowsData.BicliqueRectangle284
import Draft.Core.GateRowsData.BicliqueRectangle295
import Draft.Core.GateRowsData.BicliqueRectangle305
import Draft.Core.GateRowsData.BicliqueRectangle311
import Draft.Core.GateRowsData.BicliqueRectangle427
import Draft.Core.GateRowsData.BicliqueRectangle479
import Draft.Core.GateRowsData.BicliqueRectangle518
import Draft.Core.GateRowsData.BicliqueRectangle519
import Draft.Core.GateRowsData.BicliqueRectangle736
import Draft.Core.GateRowsData.BicliqueRectangle753
import Draft.Core.GateRowsData.BicliqueRectangle771
import Draft.Core.GateRowsData.BicliqueRectangle875
import Draft.Core.GateRowsData.BicliqueRectangle1160
import Draft.Core.GateRowsData.BicliqueRectangle1348
import Draft.Core.GateRowsData.BicliqueRectangle1349
import Draft.Core.GateRowsData.BicliqueRectangle1362
import Draft.Core.GateRowsData.BicliqueRectangle1431
import Draft.Core.GateRowsData.BicliqueRectangle1432
import Draft.Core.GateRowsData.BicliqueRectangle1435
import Draft.Core.GateRowsData.BicliqueRectangle1663
import Draft.Core.GateRowsData.BicliqueRectangle1797
import Draft.Core.GateRowsData.BicliqueRectangle1998
import Draft.Core.GateRowsData.BicliqueRectangle2154
import Draft.Core.GateRowsData.BicliqueRectangle2219
import Draft.Core.GateRowsData.BicliqueRectangle2232
import Draft.Core.GateRowsData.BicliqueRectangle2244
import Draft.Core.GateRowsData.BicliqueRectangle2247
import Draft.Core.GateRowsData.BicliqueRectangle2293
import Draft.Core.GateRowsData.BicliqueRectangle2295
import Draft.Core.GateRowsData.BicliqueRectangle2303
import Draft.Core.GateRowsData.BicliqueRectangle2365
import Draft.Core.GateRowsData.BicliqueRectangle2366
import Draft.Core.GateRowsData.BicliqueRectangle2368
import Draft.Core.GateRowsData.BicliqueRectangle2369
import Draft.Core.GateRowsData.BicliqueRectangle2575
import Draft.Core.GateRowsData.BicliqueRectangle2586
import Draft.Core.GateRowsData.BicliqueRectangle2589
import Draft.Core.GateRowsData.BicliqueRectangle2699
import Draft.Core.GateRowsData.BicliqueRectangle2802
import Draft.Core.GateRowsData.BicliqueRectangle2804
import Draft.Core.GateRowsData.BicliqueRectangle3132
import Draft.Core.GateRowsData.BicliqueRectangle3326
import Draft.Core.GateRowsData.BicliqueRectangle3328

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels20

open K33_1Traces20 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r013035112,GateStar.Bank.r023404435,GateStar.Bank.r011503321,GateStar.Bank.r024403435,GateStar.Bank.r035113111,GateStar.Bank.r001153231,GateStar.Bank.r034344250,GateStar.Bank.r001131253,GateStar.Bank.r011503321,GateStar.Bank.r011305123,GateStar.Bank.r011035213,GateStar.Bank.r023035111,GateStar.Bank.r011503312,GateStar.Bank.r011302513,GateStar.Bank.r001132153,GateStar.Bank.r014305120,GateStar.Bank.r011302540,GateStar.Bank.r345033214,GateStar.Bank.r034344214,GateStar.Bank.r035343214,GateStar.Bank.r011503420,GateStar.Bank.r345033241,GateStar.Bank.r002130154,GateStar.Bank.r002131450,GateStar.Bank.r001132450,GateStar.Bank.r002130451,GateStar.Bank.r001131451,GateStar.Bank.r045333214,GateStar.Bank.r002350141,GateStar.Bank.r023434414,GateStar.Bank.r023533414,GateStar.Bank.r034344241,GateStar.Bank.r001131154,GateStar.Bank.r001350142,GateStar.Bank.r001053241,GateStar.Bank.r001231450,GateStar.Bank.r035343241,GateStar.Bank.r045333241,GateStar.Bank.r023334514,GateStar.Bank.r001053142,GateStar.Bank.r034344223,GateStar.Bank.r044334223,GateStar.Bank.r001350151,GateStar.Bank.r001053151,GateStar.Bank.r135003211,GateStar.Bank.r024303544,GateStar.Bank.r024303454,GateStar.Bank.r013305121,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels20
