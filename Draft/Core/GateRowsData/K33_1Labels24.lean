import Draft.Core.GateRowsData.K33_1Traces24
import Draft.Core.GateRowsData.BicliqueRectangle5
import Draft.Core.GateRowsData.BicliqueRectangle91
import Draft.Core.GateRowsData.BicliqueRectangle109
import Draft.Core.GateRowsData.BicliqueRectangle115
import Draft.Core.GateRowsData.BicliqueRectangle154
import Draft.Core.GateRowsData.BicliqueRectangle223
import Draft.Core.GateRowsData.BicliqueRectangle276
import Draft.Core.GateRowsData.BicliqueRectangle295
import Draft.Core.GateRowsData.BicliqueRectangle332
import Draft.Core.GateRowsData.BicliqueRectangle343
import Draft.Core.GateRowsData.BicliqueRectangle372
import Draft.Core.GateRowsData.BicliqueRectangle549
import Draft.Core.GateRowsData.BicliqueRectangle570
import Draft.Core.GateRowsData.BicliqueRectangle621
import Draft.Core.GateRowsData.BicliqueRectangle637
import Draft.Core.GateRowsData.BicliqueRectangle736
import Draft.Core.GateRowsData.BicliqueRectangle753
import Draft.Core.GateRowsData.BicliqueRectangle890
import Draft.Core.GateRowsData.BicliqueRectangle904
import Draft.Core.GateRowsData.BicliqueRectangle968
import Draft.Core.GateRowsData.BicliqueRectangle1453
import Draft.Core.GateRowsData.BicliqueRectangle1493
import Draft.Core.GateRowsData.BicliqueRectangle2254
import Draft.Core.GateRowsData.BicliqueRectangle2271
import Draft.Core.GateRowsData.BicliqueRectangle2365
import Draft.Core.GateRowsData.BicliqueRectangle2368
import Draft.Core.GateRowsData.BicliqueRectangle2443
import Draft.Core.GateRowsData.BicliqueRectangle2445
import Draft.Core.GateRowsData.BicliqueRectangle2478
import Draft.Core.GateRowsData.BicliqueRectangle2481
import Draft.Core.GateRowsData.BicliqueRectangle2586
import Draft.Core.GateRowsData.BicliqueRectangle2589
import Draft.Core.GateRowsData.BicliqueRectangle2631
import Draft.Core.GateRowsData.BicliqueRectangle2634
import Draft.Core.GateRowsData.BicliqueRectangle2761
import Draft.Core.GateRowsData.BicliqueRectangle2802
import Draft.Core.GateRowsData.BicliqueRectangle2804
import Draft.Core.GateRowsData.BicliqueRectangle2844
import Draft.Core.GateRowsData.BicliqueRectangle3015
import Draft.Core.GateRowsData.BicliqueRectangle3071
import Draft.Core.GateRowsData.BicliqueRectangle3192
import Draft.Core.GateRowsData.BicliqueRectangle3231
import Draft.Core.GateRowsData.BicliqueRectangle3326
import Draft.Core.GateRowsData.BicliqueRectangle3328
import Draft.Core.GateRowsData.BicliqueRectangle3354
import Draft.Core.GateRowsData.BicliqueRectangle3371
import Draft.Core.GateRowsData.BicliqueRectangle3386

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels24

open K33_1Traces24 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001041550,GateStar.Bank.r133344223,GateStar.Bank.r001140055,GateStar.Bank.r134343232,GateStar.Bank.r055000114,GateStar.Bank.r045000115,GateStar.Bank.r345033214,GateStar.Bank.r345033241,GateStar.Bank.r012030451,GateStar.Bank.r444033214,GateStar.Bank.r345303421,GateStar.Bank.r012003415,GateStar.Bank.r345330412,GateStar.Bank.r034344214,GateStar.Bank.r002130154,GateStar.Bank.r034434214,GateStar.Bank.r034443214,GateStar.Bank.r002013415,GateStar.Bank.r035343214,GateStar.Bank.r035433214,GateStar.Bank.r002130451,GateStar.Bank.r034344241,GateStar.Bank.r034443241,GateStar.Bank.r034434241,GateStar.Bank.r002013145,GateStar.Bank.r001131451,GateStar.Bank.r001131154,GateStar.Bank.r001113145,GateStar.Bank.r045333214,GateStar.Bank.r035343241,GateStar.Bank.r035433241,GateStar.Bank.r045333241,GateStar.Bank.r002040451,GateStar.Bank.r004110145,GateStar.Bank.r002040154,GateStar.Bank.r004011415,GateStar.Bank.r004011145,GateStar.Bank.r001041451,GateStar.Bank.r001140154,GateStar.Bank.r004011145,GateStar.Bank.r024000415,GateStar.Bank.r001140451,GateStar.Bank.r001041154,GateStar.Bank.r001014145,GateStar.Bank.r144333214,GateStar.Bank.r024000145,GateStar.Bank.r233334214,GateStar.Bank.r001050154,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels24
