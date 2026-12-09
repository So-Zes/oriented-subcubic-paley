module

public import Draft.Core.GateRowsData.K33_0Traces1
public import Draft.Core.GateRowsData.BicliqueRectangle571
public import Draft.Core.GateRowsData.BicliqueRectangle993
public import Draft.Core.GateRowsData.BicliqueRectangle994
public import Draft.Core.GateRowsData.BicliqueRectangle998
public import Draft.Core.GateRowsData.BicliqueRectangle1035
public import Draft.Core.GateRowsData.BicliqueRectangle1174
public import Draft.Core.GateRowsData.BicliqueRectangle1183
public import Draft.Core.GateRowsData.BicliqueRectangle1279
public import Draft.Core.GateRowsData.BicliqueRectangle1520
public import Draft.Core.GateRowsData.BicliqueRectangle1706
public import Draft.Core.GateRowsData.BicliqueRectangle1748
public import Draft.Core.GateRowsData.BicliqueRectangle1750
public import Draft.Core.GateRowsData.BicliqueRectangle1784
public import Draft.Core.GateRowsData.BicliqueRectangle1814
public import Draft.Core.GateRowsData.BicliqueRectangle1819
public import Draft.Core.GateRowsData.BicliqueRectangle1857
public import Draft.Core.GateRowsData.BicliqueRectangle1859
public import Draft.Core.GateRowsData.BicliqueRectangle1861
public import Draft.Core.GateRowsData.BicliqueRectangle1888
public import Draft.Core.GateRowsData.BicliqueRectangle1889
public import Draft.Core.GateRowsData.BicliqueRectangle1890
public import Draft.Core.GateRowsData.BicliqueRectangle2210
public import Draft.Core.GateRowsData.BicliqueRectangle2289
public import Draft.Core.GateRowsData.BicliqueRectangle2358
public import Draft.Core.GateRowsData.BicliqueRectangle2384
public import Draft.Core.GateRowsData.BicliqueRectangle2385
public import Draft.Core.GateRowsData.BicliqueRectangle2420
public import Draft.Core.GateRowsData.BicliqueRectangle2422
public import Draft.Core.GateRowsData.BicliqueRectangle2423
public import Draft.Core.GateRowsData.BicliqueRectangle2424
public import Draft.Core.GateRowsData.BicliqueRectangle2426
public import Draft.Core.GateRowsData.BicliqueRectangle2427
public import Draft.Core.GateRowsData.BicliqueRectangle2484
public import Draft.Core.GateRowsData.BicliqueRectangle2508
public import Draft.Core.GateRowsData.BicliqueRectangle2517
public import Draft.Core.GateRowsData.BicliqueRectangle2518
public import Draft.Core.GateRowsData.BicliqueRectangle2519
public import Draft.Core.GateRowsData.BicliqueRectangle2568
public import Draft.Core.GateRowsData.BicliqueRectangle2577
public import Draft.Core.GateRowsData.BicliqueRectangle2608
public import Draft.Core.GateRowsData.BicliqueRectangle2788
public import Draft.Core.GateRowsData.BicliqueRectangle2846
public import Draft.Core.GateRowsData.BicliqueRectangle2946
public import Draft.Core.GateRowsData.BicliqueRectangle2948

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels1

open K33_0Traces1 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r034350454,GateStar.Bank.r034404454,GateStar.Bank.r034404553,GateStar.Bank.r045303454,GateStar.Bank.r013311112,GateStar.Bank.r012103231,GateStar.Bank.r034350445,GateStar.Bank.r023311102,GateStar.Bank.r034503445,GateStar.Bank.r034503544,GateStar.Bank.r034503454,GateStar.Bank.r123030211,GateStar.Bank.r055303444,GateStar.Bank.r034503445,GateStar.Bank.r013312111,GateStar.Bank.r011103232,GateStar.Bank.r035350444,GateStar.Bank.r011203132,GateStar.Bank.r123030121,GateStar.Bank.r034503544,GateStar.Bank.r011103232,GateStar.Bank.r035313444,GateStar.Bank.r011103140,GateStar.Bank.r013410111,GateStar.Bank.r013410102,GateStar.Bank.r024300111,GateStar.Bank.r013410201,GateStar.Bank.r013410201,GateStar.Bank.r034413535,GateStar.Bank.r034413444,GateStar.Bank.r013401121,GateStar.Bank.r013401112,GateStar.Bank.r034413355,GateStar.Bank.r034413454,GateStar.Bank.r013401202,GateStar.Bank.r004131111,GateStar.Bank.r004131211,GateStar.Bank.r004231111,GateStar.Bank.r013140111,GateStar.Bank.r034341454,GateStar.Bank.r034443414,GateStar.Bank.r013111411,GateStar.Bank.r034543414,GateStar.Bank.r013240111,GateStar.Bank.r034453414,GateStar.Bank.r004131112,GateStar.Bank.r002013421,GateStar.Bank.r013140121,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels1
