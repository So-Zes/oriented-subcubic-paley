module

public import Draft.Core.GateRowsData.K33_0Traces11
public import Draft.Core.GateRowsData.BicliqueRectangle472
public import Draft.Core.GateRowsData.BicliqueRectangle737
public import Draft.Core.GateRowsData.BicliqueRectangle1502
public import Draft.Core.GateRowsData.BicliqueRectangle1600
public import Draft.Core.GateRowsData.BicliqueRectangle1680
public import Draft.Core.GateRowsData.BicliqueRectangle1701
public import Draft.Core.GateRowsData.BicliqueRectangle1716
public import Draft.Core.GateRowsData.BicliqueRectangle1721
public import Draft.Core.GateRowsData.BicliqueRectangle1723
public import Draft.Core.GateRowsData.BicliqueRectangle1748
public import Draft.Core.GateRowsData.BicliqueRectangle1750
public import Draft.Core.GateRowsData.BicliqueRectangle1754
public import Draft.Core.GateRowsData.BicliqueRectangle1755
public import Draft.Core.GateRowsData.BicliqueRectangle1759
public import Draft.Core.GateRowsData.BicliqueRectangle1766
public import Draft.Core.GateRowsData.BicliqueRectangle1773
public import Draft.Core.GateRowsData.BicliqueRectangle1776
public import Draft.Core.GateRowsData.BicliqueRectangle1778
public import Draft.Core.GateRowsData.BicliqueRectangle1784
public import Draft.Core.GateRowsData.BicliqueRectangle1981
public import Draft.Core.GateRowsData.BicliqueRectangle2323
public import Draft.Core.GateRowsData.BicliqueRectangle2358
public import Draft.Core.GateRowsData.BicliqueRectangle2360
public import Draft.Core.GateRowsData.BicliqueRectangle2361
public import Draft.Core.GateRowsData.BicliqueRectangle2384
public import Draft.Core.GateRowsData.BicliqueRectangle2385
public import Draft.Core.GateRowsData.BicliqueRectangle2417
public import Draft.Core.GateRowsData.BicliqueRectangle2423
public import Draft.Core.GateRowsData.BicliqueRectangle2433
public import Draft.Core.GateRowsData.BicliqueRectangle2435
public import Draft.Core.GateRowsData.BicliqueRectangle2469
public import Draft.Core.GateRowsData.BicliqueRectangle2499
public import Draft.Core.GateRowsData.BicliqueRectangle2502
public import Draft.Core.GateRowsData.BicliqueRectangle2511
public import Draft.Core.GateRowsData.BicliqueRectangle2532
public import Draft.Core.GateRowsData.BicliqueRectangle2559
public import Draft.Core.GateRowsData.BicliqueRectangle2563
public import Draft.Core.GateRowsData.BicliqueRectangle2564
public import Draft.Core.GateRowsData.BicliqueRectangle2565
public import Draft.Core.GateRowsData.BicliqueRectangle2571
public import Draft.Core.GateRowsData.BicliqueRectangle2592
public import Draft.Core.GateRowsData.BicliqueRectangle2611
public import Draft.Core.GateRowsData.BicliqueRectangle3003
public import Draft.Core.GateRowsData.BicliqueRectangle3110
public import Draft.Core.GateRowsData.BicliqueRectangle3331
public import Draft.Core.GateRowsData.BicliqueRectangle3335
public import Draft.Core.GateRowsData.BicliqueRectangle3379

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels11

open K33_0Traces11 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r133335442,GateStar.Bank.r134433352,GateStar.Bank.r025000411,GateStar.Bank.r034350454,GateStar.Bank.r013230112,GateStar.Bank.r034350445,GateStar.Bank.r013131212,GateStar.Bank.r013131221,GateStar.Bank.r013131122,GateStar.Bank.r013231211,GateStar.Bank.r013231112,GateStar.Bank.r034450445,GateStar.Bank.r034540454,GateStar.Bank.r034540544,GateStar.Bank.r034540445,GateStar.Bank.r013232111,GateStar.Bank.r034341553,GateStar.Bank.r013140111,GateStar.Bank.r034341454,GateStar.Bank.r034341544,GateStar.Bank.r345033415,GateStar.Bank.r013140121,GateStar.Bank.r035343415,GateStar.Bank.r034413355,GateStar.Bank.r014230102,GateStar.Bank.r355033414,GateStar.Bank.r013240111,GateStar.Bank.r035353414,GateStar.Bank.r345033451,GateStar.Bank.r002130214,GateStar.Bank.r013041212,GateStar.Bank.r034431455,GateStar.Bank.r034431545,GateStar.Bank.r013202141,GateStar.Bank.r013111141,GateStar.Bank.r034441454,GateStar.Bank.r013141112,GateStar.Bank.r034354451,GateStar.Bank.r013141121,GateStar.Bank.r001231214,GateStar.Bank.r034453451,GateStar.Bank.r034543451,GateStar.Bank.r034354451,GateStar.Bank.r034444451,GateStar.Bank.r034534451,GateStar.Bank.r012301124,GateStar.Bank.r012031214,GateStar.Bank.r034531454,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels11
