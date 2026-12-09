module

public import Draft.Core.GateRowsData.K33_1Traces11
public import Draft.Core.GateRowsData.BicliqueRectangle122
public import Draft.Core.GateRowsData.BicliqueRectangle186
public import Draft.Core.GateRowsData.BicliqueRectangle415
public import Draft.Core.GateRowsData.BicliqueRectangle417
public import Draft.Core.GateRowsData.BicliqueRectangle489
public import Draft.Core.GateRowsData.BicliqueRectangle493
public import Draft.Core.GateRowsData.BicliqueRectangle503
public import Draft.Core.GateRowsData.BicliqueRectangle552
public import Draft.Core.GateRowsData.BicliqueRectangle561
public import Draft.Core.GateRowsData.BicliqueRectangle572
public import Draft.Core.GateRowsData.BicliqueRectangle580
public import Draft.Core.GateRowsData.BicliqueRectangle652
public import Draft.Core.GateRowsData.BicliqueRectangle710
public import Draft.Core.GateRowsData.BicliqueRectangle794
public import Draft.Core.GateRowsData.BicliqueRectangle1041
public import Draft.Core.GateRowsData.BicliqueRectangle1074
public import Draft.Core.GateRowsData.BicliqueRectangle1390
public import Draft.Core.GateRowsData.BicliqueRectangle1443
public import Draft.Core.GateRowsData.BicliqueRectangle1459
public import Draft.Core.GateRowsData.BicliqueRectangle1689
public import Draft.Core.GateRowsData.BicliqueRectangle1692
public import Draft.Core.GateRowsData.BicliqueRectangle1833
public import Draft.Core.GateRowsData.BicliqueRectangle1870
public import Draft.Core.GateRowsData.BicliqueRectangle1871
public import Draft.Core.GateRowsData.BicliqueRectangle1872
public import Draft.Core.GateRowsData.BicliqueRectangle1874
public import Draft.Core.GateRowsData.BicliqueRectangle1876
public import Draft.Core.GateRowsData.BicliqueRectangle1877
public import Draft.Core.GateRowsData.BicliqueRectangle1993
public import Draft.Core.GateRowsData.BicliqueRectangle2006
public import Draft.Core.GateRowsData.BicliqueRectangle2101
public import Draft.Core.GateRowsData.BicliqueRectangle2105
public import Draft.Core.GateRowsData.BicliqueRectangle2106
public import Draft.Core.GateRowsData.BicliqueRectangle2108
public import Draft.Core.GateRowsData.BicliqueRectangle2343
public import Draft.Core.GateRowsData.BicliqueRectangle2566
public import Draft.Core.GateRowsData.BicliqueRectangle2567
public import Draft.Core.GateRowsData.BicliqueRectangle2576
public import Draft.Core.GateRowsData.BicliqueRectangle2677
public import Draft.Core.GateRowsData.BicliqueRectangle2678
public import Draft.Core.GateRowsData.BicliqueRectangle2781
public import Draft.Core.GateRowsData.BicliqueRectangle3182
public import Draft.Core.GateRowsData.BicliqueRectangle3366
public import Draft.Core.GateRowsData.BicliqueRectangle3376
public import Draft.Core.GateRowsData.BicliqueRectangle3380
public import Draft.Core.GateRowsData.BicliqueRectangle3382

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels11

open K33_1Traces11 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r015313534,GateStar.Bank.r355303114,GateStar.Bank.r004234111,GateStar.Bank.r035533114,GateStar.Bank.r345330151,GateStar.Bank.r002013424,GateStar.Bank.r013404112,GateStar.Bank.r002140243,GateStar.Bank.r144003112,GateStar.Bank.r034543114,GateStar.Bank.r345330511,GateStar.Bank.r013404202,GateStar.Bank.r355303411,GateStar.Bank.r013044202,GateStar.Bank.r011401423,GateStar.Bank.r002041243,GateStar.Bank.r034543141,GateStar.Bank.r002113144,GateStar.Bank.r002013244,GateStar.Bank.r013044112,GateStar.Bank.r001243141,GateStar.Bank.r001234114,GateStar.Bank.r015333415,GateStar.Bank.r001240342,GateStar.Bank.r001042243,GateStar.Bank.r035533141,GateStar.Bank.r015333514,GateStar.Bank.r005110234,GateStar.Bank.r012003514,GateStar.Bank.r002013514,GateStar.Bank.r045030121,GateStar.Bank.r001150243,GateStar.Bank.r012003154,GateStar.Bank.r001150342,GateStar.Bank.r001051243,GateStar.Bank.r002013154,GateStar.Bank.r015333424,GateStar.Bank.r013404220,GateStar.Bank.r013404111,GateStar.Bank.r013404121,GateStar.Bank.r013404211,GateStar.Bank.r034113535,GateStar.Bank.r013404112,GateStar.Bank.r013404202,GateStar.Bank.r014304220,GateStar.Bank.r013315534,GateStar.Bank.r014313535,GateStar.Bank.r035113444,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels11
