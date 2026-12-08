import Draft.Core.GateRowsData.K33_0Traces13
import Draft.Core.GateRowsData.BicliqueRectangle993
import Draft.Core.GateRowsData.BicliqueRectangle994
import Draft.Core.GateRowsData.BicliqueRectangle996
import Draft.Core.GateRowsData.BicliqueRectangle998
import Draft.Core.GateRowsData.BicliqueRectangle999
import Draft.Core.GateRowsData.BicliqueRectangle1242
import Draft.Core.GateRowsData.BicliqueRectangle1260
import Draft.Core.GateRowsData.BicliqueRectangle1489
import Draft.Core.GateRowsData.BicliqueRectangle1536
import Draft.Core.GateRowsData.BicliqueRectangle1562
import Draft.Core.GateRowsData.BicliqueRectangle1706
import Draft.Core.GateRowsData.BicliqueRectangle1716
import Draft.Core.GateRowsData.BicliqueRectangle1721
import Draft.Core.GateRowsData.BicliqueRectangle1723
import Draft.Core.GateRowsData.BicliqueRectangle1773
import Draft.Core.GateRowsData.BicliqueRectangle1776
import Draft.Core.GateRowsData.BicliqueRectangle1778
import Draft.Core.GateRowsData.BicliqueRectangle1859
import Draft.Core.GateRowsData.BicliqueRectangle2210
import Draft.Core.GateRowsData.BicliqueRectangle2424
import Draft.Core.GateRowsData.BicliqueRectangle2484
import Draft.Core.GateRowsData.BicliqueRectangle2485
import Draft.Core.GateRowsData.BicliqueRectangle2502
import Draft.Core.GateRowsData.BicliqueRectangle2564
import Draft.Core.GateRowsData.BicliqueRectangle2565
import Draft.Core.GateRowsData.BicliqueRectangle2620
import Draft.Core.GateRowsData.BicliqueRectangle2637
import Draft.Core.GateRowsData.BicliqueRectangle2656
import Draft.Core.GateRowsData.BicliqueRectangle2657
import Draft.Core.GateRowsData.BicliqueRectangle2658
import Draft.Core.GateRowsData.BicliqueRectangle2662
import Draft.Core.GateRowsData.BicliqueRectangle2668
import Draft.Core.GateRowsData.BicliqueRectangle2720
import Draft.Core.GateRowsData.BicliqueRectangle2721
import Draft.Core.GateRowsData.BicliqueRectangle2722
import Draft.Core.GateRowsData.BicliqueRectangle2723
import Draft.Core.GateRowsData.BicliqueRectangle2752
import Draft.Core.GateRowsData.BicliqueRectangle2863
import Draft.Core.GateRowsData.BicliqueRectangle2902
import Draft.Core.GateRowsData.BicliqueRectangle3186

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels13

open K33_0Traces13 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r023311102,GateStar.Bank.r013131221,GateStar.Bank.r013131212,GateStar.Bank.r013131122,GateStar.Bank.r013231211,GateStar.Bank.r044404444,GateStar.Bank.r044404445,GateStar.Bank.r044404454,GateStar.Bank.r013231211,GateStar.Bank.r044404454,GateStar.Bank.r044404553,GateStar.Bank.r013131212,GateStar.Bank.r013231112,GateStar.Bank.r013131221,GateStar.Bank.r044404454,GateStar.Bank.r012113231,GateStar.Bank.r034450445,GateStar.Bank.r012131213,GateStar.Bank.r035440454,GateStar.Bank.r035440445,GateStar.Bank.r035440544,GateStar.Bank.r034540454,GateStar.Bank.r013232111,GateStar.Bank.r035440454,GateStar.Bank.r044504444,GateStar.Bank.r011113232,GateStar.Bank.r035450444,GateStar.Bank.r011123231,GateStar.Bank.r034540544,GateStar.Bank.r035440445,GateStar.Bank.r011113232,GateStar.Bank.r004131220,GateStar.Bank.r004131111,GateStar.Bank.r004131211,GateStar.Bank.r004131121,GateStar.Bank.r012030412,GateStar.Bank.r004131112,GateStar.Bank.r035433415,GateStar.Bank.r034413444,GateStar.Bank.r013401121,GateStar.Bank.r035413444,GateStar.Bank.r144303444,GateStar.Bank.r114030211,GateStar.Bank.r034443414,GateStar.Bank.r013111411,GateStar.Bank.r035443414,GateStar.Bank.r111003241,GateStar.Bank.r034443415,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels13
