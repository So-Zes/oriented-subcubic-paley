import Draft.Core.GateRowsData.K33_1Traces12
import Draft.Core.GateRowsData.BicliqueRectangle122
import Draft.Core.GateRowsData.BicliqueRectangle402
import Draft.Core.GateRowsData.BicliqueRectangle403
import Draft.Core.GateRowsData.BicliqueRectangle411
import Draft.Core.GateRowsData.BicliqueRectangle493
import Draft.Core.GateRowsData.BicliqueRectangle503
import Draft.Core.GateRowsData.BicliqueRectangle507
import Draft.Core.GateRowsData.BicliqueRectangle511
import Draft.Core.GateRowsData.BicliqueRectangle538
import Draft.Core.GateRowsData.BicliqueRectangle652
import Draft.Core.GateRowsData.BicliqueRectangle668
import Draft.Core.GateRowsData.BicliqueRectangle794
import Draft.Core.GateRowsData.BicliqueRectangle812
import Draft.Core.GateRowsData.BicliqueRectangle815
import Draft.Core.GateRowsData.BicliqueRectangle862
import Draft.Core.GateRowsData.BicliqueRectangle867
import Draft.Core.GateRowsData.BicliqueRectangle873
import Draft.Core.GateRowsData.BicliqueRectangle928
import Draft.Core.GateRowsData.BicliqueRectangle929
import Draft.Core.GateRowsData.BicliqueRectangle931
import Draft.Core.GateRowsData.BicliqueRectangle933
import Draft.Core.GateRowsData.BicliqueRectangle1388
import Draft.Core.GateRowsData.BicliqueRectangle1390
import Draft.Core.GateRowsData.BicliqueRectangle1391
import Draft.Core.GateRowsData.BicliqueRectangle1421
import Draft.Core.GateRowsData.BicliqueRectangle1426
import Draft.Core.GateRowsData.BicliqueRectangle1644
import Draft.Core.GateRowsData.BicliqueRectangle1688
import Draft.Core.GateRowsData.BicliqueRectangle1689
import Draft.Core.GateRowsData.BicliqueRectangle1692
import Draft.Core.GateRowsData.BicliqueRectangle1894
import Draft.Core.GateRowsData.BicliqueRectangle1900
import Draft.Core.GateRowsData.BicliqueRectangle1901
import Draft.Core.GateRowsData.BicliqueRectangle1904
import Draft.Core.GateRowsData.BicliqueRectangle1906
import Draft.Core.GateRowsData.BicliqueRectangle1931
import Draft.Core.GateRowsData.BicliqueRectangle1933
import Draft.Core.GateRowsData.BicliqueRectangle1974
import Draft.Core.GateRowsData.BicliqueRectangle2033
import Draft.Core.GateRowsData.BicliqueRectangle2036
import Draft.Core.GateRowsData.BicliqueRectangle2101
import Draft.Core.GateRowsData.BicliqueRectangle2105
import Draft.Core.GateRowsData.BicliqueRectangle2108
import Draft.Core.GateRowsData.BicliqueRectangle2273
import Draft.Core.GateRowsData.BicliqueRectangle2350
import Draft.Core.GateRowsData.BicliqueRectangle2870
import Draft.Core.GateRowsData.BicliqueRectangle2887
import Draft.Core.GateRowsData.BicliqueRectangle2987

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels12

open K33_1Traces12 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r002143240,GateStar.Bank.r015313534,GateStar.Bank.r002140243,GateStar.Bank.r002340142,GateStar.Bank.r013044111,GateStar.Bank.r034131454,GateStar.Bank.r001341142,GateStar.Bank.r013044202,GateStar.Bank.r013044112,GateStar.Bank.r015333415,GateStar.Bank.r013434414,GateStar.Bank.r013435414,GateStar.Bank.r013434415,GateStar.Bank.r011401413,GateStar.Bank.r014413435,GateStar.Bank.r001143141,GateStar.Bank.r011413411,GateStar.Bank.r001143241,GateStar.Bank.r011401423,GateStar.Bank.r001243141,GateStar.Bank.r013413535,GateStar.Bank.r013534414,GateStar.Bank.r002043241,GateStar.Bank.r014134120,GateStar.Bank.r002143141,GateStar.Bank.r002041243,GateStar.Bank.r002340241,GateStar.Bank.r002341240,GateStar.Bank.r001341241,GateStar.Bank.r001240342,GateStar.Bank.r015333514,GateStar.Bank.r012430420,GateStar.Bank.r013434514,GateStar.Bank.r011404213,GateStar.Bank.r001143142,GateStar.Bank.r001042243,GateStar.Bank.r001440232,GateStar.Bank.r013533514,GateStar.Bank.r113343505,GateStar.Bank.r113133355,GateStar.Bank.r004044111,GateStar.Bank.r004044211,GateStar.Bank.r004044121,GateStar.Bank.r133335115,GateStar.Bank.r004044112,GateStar.Bank.r024000424,GateStar.Bank.r011401440,GateStar.Bank.r014404120,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels12
