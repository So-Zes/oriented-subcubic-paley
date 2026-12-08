import Draft.Core.GateRowsData.K33_1Traces19
import Draft.Core.GateRowsData.BicliqueRectangle10
import Draft.Core.GateRowsData.BicliqueRectangle31
import Draft.Core.GateRowsData.BicliqueRectangle114
import Draft.Core.GateRowsData.BicliqueRectangle129
import Draft.Core.GateRowsData.BicliqueRectangle228
import Draft.Core.GateRowsData.BicliqueRectangle274
import Draft.Core.GateRowsData.BicliqueRectangle302
import Draft.Core.GateRowsData.BicliqueRectangle317
import Draft.Core.GateRowsData.BicliqueRectangle341
import Draft.Core.GateRowsData.BicliqueRectangle382
import Draft.Core.GateRowsData.BicliqueRectangle552
import Draft.Core.GateRowsData.BicliqueRectangle580
import Draft.Core.GateRowsData.BicliqueRectangle620
import Draft.Core.GateRowsData.BicliqueRectangle734
import Draft.Core.GateRowsData.BicliqueRectangle760
import Draft.Core.GateRowsData.BicliqueRectangle912
import Draft.Core.GateRowsData.BicliqueRectangle1325
import Draft.Core.GateRowsData.BicliqueRectangle1443
import Draft.Core.GateRowsData.BicliqueRectangle1459
import Draft.Core.GateRowsData.BicliqueRectangle1496
import Draft.Core.GateRowsData.BicliqueRectangle1668
import Draft.Core.GateRowsData.BicliqueRectangle1796
import Draft.Core.GateRowsData.BicliqueRectangle1797
import Draft.Core.GateRowsData.BicliqueRectangle2060
import Draft.Core.GateRowsData.BicliqueRectangle2080
import Draft.Core.GateRowsData.BicliqueRectangle2202
import Draft.Core.GateRowsData.BicliqueRectangle2204
import Draft.Core.GateRowsData.BicliqueRectangle2228
import Draft.Core.GateRowsData.BicliqueRectangle2257
import Draft.Core.GateRowsData.BicliqueRectangle2277
import Draft.Core.GateRowsData.BicliqueRectangle2362
import Draft.Core.GateRowsData.BicliqueRectangle2440
import Draft.Core.GateRowsData.BicliqueRectangle2473
import Draft.Core.GateRowsData.BicliqueRectangle2475
import Draft.Core.GateRowsData.BicliqueRectangle2581
import Draft.Core.GateRowsData.BicliqueRectangle2583
import Draft.Core.GateRowsData.BicliqueRectangle2625
import Draft.Core.GateRowsData.BicliqueRectangle2627
import Draft.Core.GateRowsData.BicliqueRectangle2798
import Draft.Core.GateRowsData.BicliqueRectangle2895
import Draft.Core.GateRowsData.BicliqueRectangle2920
import Draft.Core.GateRowsData.BicliqueRectangle2989
import Draft.Core.GateRowsData.BicliqueRectangle3012
import Draft.Core.GateRowsData.BicliqueRectangle3034
import Draft.Core.GateRowsData.BicliqueRectangle3227
import Draft.Core.GateRowsData.BicliqueRectangle3229
import Draft.Core.GateRowsData.BicliqueRectangle3353
import Draft.Core.GateRowsData.BicliqueRectangle3385

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels19

open K33_1Traces19 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r012030541,GateStar.Bank.r444033124,GateStar.Bank.r345303412,GateStar.Bank.r012003514,GateStar.Bank.r012003154,GateStar.Bank.r034344124,GateStar.Bank.r002130145,GateStar.Bank.r034434124,GateStar.Bank.r034443124,GateStar.Bank.r002013514,GateStar.Bank.r035343124,GateStar.Bank.r035433124,GateStar.Bank.r002130541,GateStar.Bank.r011301415,GateStar.Bank.r034443142,GateStar.Bank.r001134115,GateStar.Bank.r002013154,GateStar.Bank.r001131541,GateStar.Bank.r001131145,GateStar.Bank.r001113154,GateStar.Bank.r045333124,GateStar.Bank.r035343142,GateStar.Bank.r035433142,GateStar.Bank.r123000154,GateStar.Bank.r133335124,GateStar.Bank.r133344124,GateStar.Bank.r002040145,GateStar.Bank.r004011514,GateStar.Bank.r133434142,GateStar.Bank.r001041541,GateStar.Bank.r001140145,GateStar.Bank.r001014514,GateStar.Bank.r024000514,GateStar.Bank.r001140541,GateStar.Bank.r001044115,GateStar.Bank.r001014154,GateStar.Bank.r114000154,GateStar.Bank.r024000154,GateStar.Bank.r233334124,GateStar.Bank.r233334142,GateStar.Bank.r015000514,GateStar.Bank.r015000154,GateStar.Bank.r013305121,GateStar.Bank.r023304544,GateStar.Bank.r013305112,GateStar.Bank.r023305111,GateStar.Bank.r013035211,GateStar.Bank.r023403544,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels19
