module

public import Draft.Core.GateRowsData.K33_1Traces14
public import Draft.Core.GateRowsData.BicliqueRectangle129
public import Draft.Core.GateRowsData.BicliqueRectangle136
public import Draft.Core.GateRowsData.BicliqueRectangle142
public import Draft.Core.GateRowsData.BicliqueRectangle341
public import Draft.Core.GateRowsData.BicliqueRectangle382
public import Draft.Core.GateRowsData.BicliqueRectangle531
public import Draft.Core.GateRowsData.BicliqueRectangle536
public import Draft.Core.GateRowsData.BicliqueRectangle541
public import Draft.Core.GateRowsData.BicliqueRectangle543
public import Draft.Core.GateRowsData.BicliqueRectangle620
public import Draft.Core.GateRowsData.BicliqueRectangle671
public import Draft.Core.GateRowsData.BicliqueRectangle882
public import Draft.Core.GateRowsData.BicliqueRectangle952
public import Draft.Core.GateRowsData.BicliqueRectangle1000
public import Draft.Core.GateRowsData.BicliqueRectangle1003
public import Draft.Core.GateRowsData.BicliqueRectangle1005
public import Draft.Core.GateRowsData.BicliqueRectangle1041
public import Draft.Core.GateRowsData.BicliqueRectangle1100
public import Draft.Core.GateRowsData.BicliqueRectangle1324
public import Draft.Core.GateRowsData.BicliqueRectangle1354
public import Draft.Core.GateRowsData.BicliqueRectangle1424
public import Draft.Core.GateRowsData.BicliqueRectangle1624
public import Draft.Core.GateRowsData.BicliqueRectangle1707
public import Draft.Core.GateRowsData.BicliqueRectangle1831
public import Draft.Core.GateRowsData.BicliqueRectangle1987
public import Draft.Core.GateRowsData.BicliqueRectangle1990
public import Draft.Core.GateRowsData.BicliqueRectangle2257
public import Draft.Core.GateRowsData.BicliqueRectangle2277
public import Draft.Core.GateRowsData.BicliqueRectangle2296
public import Draft.Core.GateRowsData.BicliqueRectangle2471
public import Draft.Core.GateRowsData.BicliqueRectangle2474
public import Draft.Core.GateRowsData.BicliqueRectangle2506
public import Draft.Core.GateRowsData.BicliqueRectangle2507
public import Draft.Core.GateRowsData.BicliqueRectangle2566
public import Draft.Core.GateRowsData.BicliqueRectangle2609
public import Draft.Core.GateRowsData.BicliqueRectangle2660
public import Draft.Core.GateRowsData.BicliqueRectangle2677
public import Draft.Core.GateRowsData.BicliqueRectangle2764
public import Draft.Core.GateRowsData.BicliqueRectangle2769
public import Draft.Core.GateRowsData.BicliqueRectangle2895
public import Draft.Core.GateRowsData.BicliqueRectangle2903
public import Draft.Core.GateRowsData.BicliqueRectangle2905
public import Draft.Core.GateRowsData.BicliqueRectangle3012
public import Draft.Core.GateRowsData.BicliqueRectangle3182
public import Draft.Core.GateRowsData.BicliqueRectangle3184
public import Draft.Core.GateRowsData.BicliqueRectangle3378
public import Draft.Core.GateRowsData.BicliqueRectangle3380
public import Draft.Core.GateRowsData.BicliqueRectangle3382

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels14

open K33_1Traces14 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r024000514,GateStar.Bank.r004054210,GateStar.Bank.r011404510,GateStar.Bank.r002044150,GateStar.Bank.r133344124,GateStar.Bank.r001140145,GateStar.Bank.r001440052,GateStar.Bank.r001044250,GateStar.Bank.r002040145,GateStar.Bank.r002440150,GateStar.Bank.r001450411,GateStar.Bank.r045000241,GateStar.Bank.r001140541,GateStar.Bank.r114000154,GateStar.Bank.r001440151,GateStar.Bank.r001044151,GateStar.Bank.r001044115,GateStar.Bank.r001440250,GateStar.Bank.r045000142,GateStar.Bank.r024000154,GateStar.Bank.r355033114,GateStar.Bank.r114033444,GateStar.Bank.r144003211,GateStar.Bank.r114033454,GateStar.Bank.r355303114,GateStar.Bank.r144003112,GateStar.Bank.r355303411,GateStar.Bank.r014304111,GateStar.Bank.r014304121,GateStar.Bank.r024304111,GateStar.Bank.r004134111,GateStar.Bank.r004134211,GateStar.Bank.r034443114,GateStar.Bank.r013111414,GateStar.Bank.r034453114,GateStar.Bank.r004234111,GateStar.Bank.r034543114,GateStar.Bank.r013314544,GateStar.Bank.r035353114,GateStar.Bank.r004134121,GateStar.Bank.r035443114,GateStar.Bank.r035533114,GateStar.Bank.r011301414,GateStar.Bank.r012310441,GateStar.Bank.r011304124,GateStar.Bank.r034443141,GateStar.Bank.r034453141,GateStar.Bank.r011013144,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels14
