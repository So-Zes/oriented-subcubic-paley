import Draft.Core.GateRowsData.K33_1Traces16
import Draft.Core.GateRowsData.BicliqueRectangle4
import Draft.Core.GateRowsData.BicliqueRectangle10
import Draft.Core.GateRowsData.BicliqueRectangle15
import Draft.Core.GateRowsData.BicliqueRectangle31
import Draft.Core.GateRowsData.BicliqueRectangle64
import Draft.Core.GateRowsData.BicliqueRectangle75
import Draft.Core.GateRowsData.BicliqueRectangle128
import Draft.Core.GateRowsData.BicliqueRectangle131
import Draft.Core.GateRowsData.BicliqueRectangle138
import Draft.Core.GateRowsData.BicliqueRectangle188
import Draft.Core.GateRowsData.BicliqueRectangle204
import Draft.Core.GateRowsData.BicliqueRectangle242
import Draft.Core.GateRowsData.BicliqueRectangle386
import Draft.Core.GateRowsData.BicliqueRectangle391
import Draft.Core.GateRowsData.BicliqueRectangle414
import Draft.Core.GateRowsData.BicliqueRectangle421
import Draft.Core.GateRowsData.BicliqueRectangle445
import Draft.Core.GateRowsData.BicliqueRectangle499
import Draft.Core.GateRowsData.BicliqueRectangle572
import Draft.Core.GateRowsData.BicliqueRectangle739
import Draft.Core.GateRowsData.BicliqueRectangle804
import Draft.Core.GateRowsData.BicliqueRectangle912
import Draft.Core.GateRowsData.BicliqueRectangle1001
import Draft.Core.GateRowsData.BicliqueRectangle1072
import Draft.Core.GateRowsData.BicliqueRectangle1228
import Draft.Core.GateRowsData.BicliqueRectangle1330
import Draft.Core.GateRowsData.BicliqueRectangle1419
import Draft.Core.GateRowsData.BicliqueRectangle1589
import Draft.Core.GateRowsData.BicliqueRectangle2311
import Draft.Core.GateRowsData.BicliqueRectangle2324
import Draft.Core.GateRowsData.BicliqueRectangle2363
import Draft.Core.GateRowsData.BicliqueRectangle2394
import Draft.Core.GateRowsData.BicliqueRectangle2472
import Draft.Core.GateRowsData.BicliqueRectangle2476
import Draft.Core.GateRowsData.BicliqueRectangle2864
import Draft.Core.GateRowsData.BicliqueRectangle2907
import Draft.Core.GateRowsData.BicliqueRectangle2909
import Draft.Core.GateRowsData.BicliqueRectangle3034
import Draft.Core.GateRowsData.BicliqueRectangle3179
import Draft.Core.GateRowsData.BicliqueRectangle3181
import Draft.Core.GateRowsData.BicliqueRectangle3243
import Draft.Core.GateRowsData.BicliqueRectangle3244
import Draft.Core.GateRowsData.BicliqueRectangle3321
import Draft.Core.GateRowsData.BicliqueRectangle3343
import Draft.Core.GateRowsData.BicliqueRectangle3358
import Draft.Core.GateRowsData.BicliqueRectangle3366
import Draft.Core.GateRowsData.BicliqueRectangle3376

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels16

open K33_1Traces16 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r002140441,GateStar.Bank.r001044114,GateStar.Bank.r011404114,GateStar.Bank.r001044214,GateStar.Bank.r001014144,GateStar.Bank.r011104414,GateStar.Bank.r001114144,GateStar.Bank.r001014244,GateStar.Bank.r114333144,GateStar.Bank.r001141441,GateStar.Bank.r001141144,GateStar.Bank.r001114144,GateStar.Bank.r144000214,GateStar.Bank.r001240441,GateStar.Bank.r001044124,GateStar.Bank.r001024144,GateStar.Bank.r114333154,GateStar.Bank.r233335114,GateStar.Bank.r005110144,GateStar.Bank.r233335141,GateStar.Bank.r004011514,GateStar.Bank.r001014514,GateStar.Bank.r001051441,GateStar.Bank.r001150144,GateStar.Bank.r133434142,GateStar.Bank.r025000414,GateStar.Bank.r001150441,GateStar.Bank.r001054114,GateStar.Bank.r001014154,GateStar.Bank.r144000115,GateStar.Bank.r025000144,GateStar.Bank.r345033115,GateStar.Bank.r012300424,GateStar.Bank.r345303115,GateStar.Bank.r111003244,GateStar.Bank.r345303511,GateStar.Bank.r345330151,GateStar.Bank.r345330511,GateStar.Bank.r011301442,GateStar.Bank.r002130244,GateStar.Bank.r004134112,GateStar.Bank.r034443115,GateStar.Bank.r002013424,GateStar.Bank.r001230244,GateStar.Bank.r001023424,GateStar.Bank.r034353151,GateStar.Bank.r034344151,GateStar.Bank.r034443151,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels16
