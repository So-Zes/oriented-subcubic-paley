import Draft.Core.GateRowsData.K33_0Traces6
import Draft.Core.GateRowsData.BicliqueRectangle347
import Draft.Core.GateRowsData.BicliqueRectangle438
import Draft.Core.GateRowsData.BicliqueRectangle793
import Draft.Core.GateRowsData.BicliqueRectangle885
import Draft.Core.GateRowsData.BicliqueRectangle899
import Draft.Core.GateRowsData.BicliqueRectangle963
import Draft.Core.GateRowsData.BicliqueRectangle978
import Draft.Core.GateRowsData.BicliqueRectangle991
import Draft.Core.GateRowsData.BicliqueRectangle1011
import Draft.Core.GateRowsData.BicliqueRectangle1012
import Draft.Core.GateRowsData.BicliqueRectangle1013
import Draft.Core.GateRowsData.BicliqueRectangle1015
import Draft.Core.GateRowsData.BicliqueRectangle1016
import Draft.Core.GateRowsData.BicliqueRectangle1017
import Draft.Core.GateRowsData.BicliqueRectangle1220
import Draft.Core.GateRowsData.BicliqueRectangle1224
import Draft.Core.GateRowsData.BicliqueRectangle1274
import Draft.Core.GateRowsData.BicliqueRectangle1345
import Draft.Core.GateRowsData.BicliqueRectangle1439
import Draft.Core.GateRowsData.BicliqueRectangle1706
import Draft.Core.GateRowsData.BicliqueRectangle1857
import Draft.Core.GateRowsData.BicliqueRectangle1859
import Draft.Core.GateRowsData.BicliqueRectangle1865
import Draft.Core.GateRowsData.BicliqueRectangle1985
import Draft.Core.GateRowsData.BicliqueRectangle2281
import Draft.Core.GateRowsData.BicliqueRectangle2283
import Draft.Core.GateRowsData.BicliqueRectangle2374
import Draft.Core.GateRowsData.BicliqueRectangle2424
import Draft.Core.GateRowsData.BicliqueRectangle2484
import Draft.Core.GateRowsData.BicliqueRectangle2485
import Draft.Core.GateRowsData.BicliqueRectangle2492
import Draft.Core.GateRowsData.BicliqueRectangle2568
import Draft.Core.GateRowsData.BicliqueRectangle2620
import Draft.Core.GateRowsData.BicliqueRectangle2662
import Draft.Core.GateRowsData.BicliqueRectangle2858
import Draft.Core.GateRowsData.BicliqueRectangle2983
import Draft.Core.GateRowsData.BicliqueRectangle3016
import Draft.Core.GateRowsData.BicliqueRectangle3037
import Draft.Core.GateRowsData.BicliqueRectangle3188
import Draft.Core.GateRowsData.BicliqueRectangle3336
import Draft.Core.GateRowsData.BicliqueRectangle3377

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels6

open K33_0Traces6 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r034413444,GateStar.Bank.r013401121,GateStar.Bank.r034443414,GateStar.Bank.r013111411,GateStar.Bank.r034443415,GateStar.Bank.r035413444,GateStar.Bank.r035443414,GateStar.Bank.r144303454,GateStar.Bank.r345330514,GateStar.Bank.r013401112,GateStar.Bank.r034543414,GateStar.Bank.r002140213,GateStar.Bank.r345033514,GateStar.Bank.r014302120,GateStar.Bank.r034344514,GateStar.Bank.r011302240,GateStar.Bank.r001230124,GateStar.Bank.r024030211,GateStar.Bank.r111003142,GateStar.Bank.r013402111,GateStar.Bank.r034443514,GateStar.Bank.r011203042,GateStar.Bank.r024030121,GateStar.Bank.r012003142,GateStar.Bank.r001140223,GateStar.Bank.r004110140,GateStar.Bank.r004140210,GateStar.Bank.r004140120,GateStar.Bank.r004011410,GateStar.Bank.r004140201,GateStar.Bank.r004011140,GateStar.Bank.r133314444,GateStar.Bank.r004140021,GateStar.Bank.r004140102,GateStar.Bank.r004140012,GateStar.Bank.r004011140,GateStar.Bank.r133314444,GateStar.Bank.r133434351,GateStar.Bank.r004011140,GateStar.Bank.r133314444,GateStar.Bank.r011104140,GateStar.Bank.r133434351,GateStar.Bank.r004140012,GateStar.Bank.r004140021,GateStar.Bank.r133344414,GateStar.Bank.r004120411,GateStar.Bank.r004110241,GateStar.Bank.r011104410,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels6
