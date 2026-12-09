module

public import Draft.Core.GateRowsData.K33_0Traces6
public import Draft.Core.GateRowsData.BicliqueRectangle347
public import Draft.Core.GateRowsData.BicliqueRectangle438
public import Draft.Core.GateRowsData.BicliqueRectangle793
public import Draft.Core.GateRowsData.BicliqueRectangle885
public import Draft.Core.GateRowsData.BicliqueRectangle899
public import Draft.Core.GateRowsData.BicliqueRectangle963
public import Draft.Core.GateRowsData.BicliqueRectangle978
public import Draft.Core.GateRowsData.BicliqueRectangle991
public import Draft.Core.GateRowsData.BicliqueRectangle1011
public import Draft.Core.GateRowsData.BicliqueRectangle1012
public import Draft.Core.GateRowsData.BicliqueRectangle1013
public import Draft.Core.GateRowsData.BicliqueRectangle1015
public import Draft.Core.GateRowsData.BicliqueRectangle1016
public import Draft.Core.GateRowsData.BicliqueRectangle1017
public import Draft.Core.GateRowsData.BicliqueRectangle1220
public import Draft.Core.GateRowsData.BicliqueRectangle1224
public import Draft.Core.GateRowsData.BicliqueRectangle1274
public import Draft.Core.GateRowsData.BicliqueRectangle1345
public import Draft.Core.GateRowsData.BicliqueRectangle1439
public import Draft.Core.GateRowsData.BicliqueRectangle1706
public import Draft.Core.GateRowsData.BicliqueRectangle1857
public import Draft.Core.GateRowsData.BicliqueRectangle1859
public import Draft.Core.GateRowsData.BicliqueRectangle1865
public import Draft.Core.GateRowsData.BicliqueRectangle1985
public import Draft.Core.GateRowsData.BicliqueRectangle2281
public import Draft.Core.GateRowsData.BicliqueRectangle2283
public import Draft.Core.GateRowsData.BicliqueRectangle2374
public import Draft.Core.GateRowsData.BicliqueRectangle2424
public import Draft.Core.GateRowsData.BicliqueRectangle2484
public import Draft.Core.GateRowsData.BicliqueRectangle2485
public import Draft.Core.GateRowsData.BicliqueRectangle2492
public import Draft.Core.GateRowsData.BicliqueRectangle2568
public import Draft.Core.GateRowsData.BicliqueRectangle2620
public import Draft.Core.GateRowsData.BicliqueRectangle2662
public import Draft.Core.GateRowsData.BicliqueRectangle2858
public import Draft.Core.GateRowsData.BicliqueRectangle2983
public import Draft.Core.GateRowsData.BicliqueRectangle3016
public import Draft.Core.GateRowsData.BicliqueRectangle3037
public import Draft.Core.GateRowsData.BicliqueRectangle3188
public import Draft.Core.GateRowsData.BicliqueRectangle3336
public import Draft.Core.GateRowsData.BicliqueRectangle3377

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels6

open K33_0Traces6 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r034413444,GateStar.Bank.r013401121,GateStar.Bank.r034443414,GateStar.Bank.r013111411,GateStar.Bank.r034443415,GateStar.Bank.r035413444,GateStar.Bank.r035443414,GateStar.Bank.r144303454,GateStar.Bank.r345330514,GateStar.Bank.r013401112,GateStar.Bank.r034543414,GateStar.Bank.r002140213,GateStar.Bank.r345033514,GateStar.Bank.r014302120,GateStar.Bank.r034344514,GateStar.Bank.r011302240,GateStar.Bank.r001230124,GateStar.Bank.r024030211,GateStar.Bank.r111003142,GateStar.Bank.r013402111,GateStar.Bank.r034443514,GateStar.Bank.r011203042,GateStar.Bank.r024030121,GateStar.Bank.r012003142,GateStar.Bank.r001140223,GateStar.Bank.r004110140,GateStar.Bank.r004140210,GateStar.Bank.r004140120,GateStar.Bank.r004011410,GateStar.Bank.r004140201,GateStar.Bank.r004011140,GateStar.Bank.r133314444,GateStar.Bank.r004140021,GateStar.Bank.r004140102,GateStar.Bank.r004140012,GateStar.Bank.r004011140,GateStar.Bank.r133314444,GateStar.Bank.r133434351,GateStar.Bank.r004011140,GateStar.Bank.r133314444,GateStar.Bank.r011104140,GateStar.Bank.r133434351,GateStar.Bank.r004140012,GateStar.Bank.r004140021,GateStar.Bank.r133344414,GateStar.Bank.r004120411,GateStar.Bank.r004110241,GateStar.Bank.r011104410,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels6
