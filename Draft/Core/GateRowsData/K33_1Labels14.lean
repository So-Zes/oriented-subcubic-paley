import Draft.Core.GateRowsData.K33_1Traces14
import Draft.Core.GateRowsData.BicliqueRectangle129
import Draft.Core.GateRowsData.BicliqueRectangle136
import Draft.Core.GateRowsData.BicliqueRectangle142
import Draft.Core.GateRowsData.BicliqueRectangle341
import Draft.Core.GateRowsData.BicliqueRectangle382
import Draft.Core.GateRowsData.BicliqueRectangle531
import Draft.Core.GateRowsData.BicliqueRectangle536
import Draft.Core.GateRowsData.BicliqueRectangle541
import Draft.Core.GateRowsData.BicliqueRectangle543
import Draft.Core.GateRowsData.BicliqueRectangle620
import Draft.Core.GateRowsData.BicliqueRectangle671
import Draft.Core.GateRowsData.BicliqueRectangle882
import Draft.Core.GateRowsData.BicliqueRectangle952
import Draft.Core.GateRowsData.BicliqueRectangle1000
import Draft.Core.GateRowsData.BicliqueRectangle1003
import Draft.Core.GateRowsData.BicliqueRectangle1005
import Draft.Core.GateRowsData.BicliqueRectangle1041
import Draft.Core.GateRowsData.BicliqueRectangle1100
import Draft.Core.GateRowsData.BicliqueRectangle1324
import Draft.Core.GateRowsData.BicliqueRectangle1354
import Draft.Core.GateRowsData.BicliqueRectangle1424
import Draft.Core.GateRowsData.BicliqueRectangle1624
import Draft.Core.GateRowsData.BicliqueRectangle1707
import Draft.Core.GateRowsData.BicliqueRectangle1831
import Draft.Core.GateRowsData.BicliqueRectangle1987
import Draft.Core.GateRowsData.BicliqueRectangle1990
import Draft.Core.GateRowsData.BicliqueRectangle2257
import Draft.Core.GateRowsData.BicliqueRectangle2277
import Draft.Core.GateRowsData.BicliqueRectangle2296
import Draft.Core.GateRowsData.BicliqueRectangle2471
import Draft.Core.GateRowsData.BicliqueRectangle2474
import Draft.Core.GateRowsData.BicliqueRectangle2506
import Draft.Core.GateRowsData.BicliqueRectangle2507
import Draft.Core.GateRowsData.BicliqueRectangle2566
import Draft.Core.GateRowsData.BicliqueRectangle2609
import Draft.Core.GateRowsData.BicliqueRectangle2660
import Draft.Core.GateRowsData.BicliqueRectangle2677
import Draft.Core.GateRowsData.BicliqueRectangle2764
import Draft.Core.GateRowsData.BicliqueRectangle2769
import Draft.Core.GateRowsData.BicliqueRectangle2895
import Draft.Core.GateRowsData.BicliqueRectangle2903
import Draft.Core.GateRowsData.BicliqueRectangle2905
import Draft.Core.GateRowsData.BicliqueRectangle3012
import Draft.Core.GateRowsData.BicliqueRectangle3182
import Draft.Core.GateRowsData.BicliqueRectangle3184
import Draft.Core.GateRowsData.BicliqueRectangle3378
import Draft.Core.GateRowsData.BicliqueRectangle3380
import Draft.Core.GateRowsData.BicliqueRectangle3382

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels14

open K33_1Traces14 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r024000514,GateStar.Bank.r004054210,GateStar.Bank.r011404510,GateStar.Bank.r002044150,GateStar.Bank.r133344124,GateStar.Bank.r001140145,GateStar.Bank.r001440052,GateStar.Bank.r001044250,GateStar.Bank.r002040145,GateStar.Bank.r002440150,GateStar.Bank.r001450411,GateStar.Bank.r045000241,GateStar.Bank.r001140541,GateStar.Bank.r114000154,GateStar.Bank.r001440151,GateStar.Bank.r001044151,GateStar.Bank.r001044115,GateStar.Bank.r001440250,GateStar.Bank.r045000142,GateStar.Bank.r024000154,GateStar.Bank.r355033114,GateStar.Bank.r114033444,GateStar.Bank.r144003211,GateStar.Bank.r114033454,GateStar.Bank.r355303114,GateStar.Bank.r144003112,GateStar.Bank.r355303411,GateStar.Bank.r014304111,GateStar.Bank.r014304121,GateStar.Bank.r024304111,GateStar.Bank.r004134111,GateStar.Bank.r004134211,GateStar.Bank.r034443114,GateStar.Bank.r013111414,GateStar.Bank.r034453114,GateStar.Bank.r004234111,GateStar.Bank.r034543114,GateStar.Bank.r013314544,GateStar.Bank.r035353114,GateStar.Bank.r004134121,GateStar.Bank.r035443114,GateStar.Bank.r035533114,GateStar.Bank.r011301414,GateStar.Bank.r012310441,GateStar.Bank.r011304124,GateStar.Bank.r034443141,GateStar.Bank.r034453141,GateStar.Bank.r011013144,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels14
