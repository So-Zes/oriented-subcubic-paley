module

public import Draft.Core.GateRowsData.K33_0Traces13
public import Draft.Core.GateRowsData.BicliqueRectangle993
public import Draft.Core.GateRowsData.BicliqueRectangle994
public import Draft.Core.GateRowsData.BicliqueRectangle996
public import Draft.Core.GateRowsData.BicliqueRectangle998
public import Draft.Core.GateRowsData.BicliqueRectangle999
public import Draft.Core.GateRowsData.BicliqueRectangle1242
public import Draft.Core.GateRowsData.BicliqueRectangle1260
public import Draft.Core.GateRowsData.BicliqueRectangle1489
public import Draft.Core.GateRowsData.BicliqueRectangle1536
public import Draft.Core.GateRowsData.BicliqueRectangle1562
public import Draft.Core.GateRowsData.BicliqueRectangle1706
public import Draft.Core.GateRowsData.BicliqueRectangle1716
public import Draft.Core.GateRowsData.BicliqueRectangle1721
public import Draft.Core.GateRowsData.BicliqueRectangle1723
public import Draft.Core.GateRowsData.BicliqueRectangle1773
public import Draft.Core.GateRowsData.BicliqueRectangle1776
public import Draft.Core.GateRowsData.BicliqueRectangle1778
public import Draft.Core.GateRowsData.BicliqueRectangle1859
public import Draft.Core.GateRowsData.BicliqueRectangle2210
public import Draft.Core.GateRowsData.BicliqueRectangle2424
public import Draft.Core.GateRowsData.BicliqueRectangle2484
public import Draft.Core.GateRowsData.BicliqueRectangle2485
public import Draft.Core.GateRowsData.BicliqueRectangle2502
public import Draft.Core.GateRowsData.BicliqueRectangle2564
public import Draft.Core.GateRowsData.BicliqueRectangle2565
public import Draft.Core.GateRowsData.BicliqueRectangle2620
public import Draft.Core.GateRowsData.BicliqueRectangle2637
public import Draft.Core.GateRowsData.BicliqueRectangle2656
public import Draft.Core.GateRowsData.BicliqueRectangle2657
public import Draft.Core.GateRowsData.BicliqueRectangle2658
public import Draft.Core.GateRowsData.BicliqueRectangle2662
public import Draft.Core.GateRowsData.BicliqueRectangle2668
public import Draft.Core.GateRowsData.BicliqueRectangle2720
public import Draft.Core.GateRowsData.BicliqueRectangle2721
public import Draft.Core.GateRowsData.BicliqueRectangle2722
public import Draft.Core.GateRowsData.BicliqueRectangle2723
public import Draft.Core.GateRowsData.BicliqueRectangle2752
public import Draft.Core.GateRowsData.BicliqueRectangle2863
public import Draft.Core.GateRowsData.BicliqueRectangle2902
public import Draft.Core.GateRowsData.BicliqueRectangle3186

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels13

open K33_0Traces13 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r023311102,GateStar.Bank.r013131221,GateStar.Bank.r013131212,GateStar.Bank.r013131122,GateStar.Bank.r013231211,GateStar.Bank.r044404444,GateStar.Bank.r044404445,GateStar.Bank.r044404454,GateStar.Bank.r013231211,GateStar.Bank.r044404454,GateStar.Bank.r044404553,GateStar.Bank.r013131212,GateStar.Bank.r013231112,GateStar.Bank.r013131221,GateStar.Bank.r044404454,GateStar.Bank.r012113231,GateStar.Bank.r034450445,GateStar.Bank.r012131213,GateStar.Bank.r035440454,GateStar.Bank.r035440445,GateStar.Bank.r035440544,GateStar.Bank.r034540454,GateStar.Bank.r013232111,GateStar.Bank.r035440454,GateStar.Bank.r044504444,GateStar.Bank.r011113232,GateStar.Bank.r035450444,GateStar.Bank.r011123231,GateStar.Bank.r034540544,GateStar.Bank.r035440445,GateStar.Bank.r011113232,GateStar.Bank.r004131220,GateStar.Bank.r004131111,GateStar.Bank.r004131211,GateStar.Bank.r004131121,GateStar.Bank.r012030412,GateStar.Bank.r004131112,GateStar.Bank.r035433415,GateStar.Bank.r034413444,GateStar.Bank.r013401121,GateStar.Bank.r035413444,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r034443414,GateStar.Bank.r013111411,GateStar.Bank.r035443414,GateStar.Bank.r111003241,GateStar.Bank.r034443415,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels13
