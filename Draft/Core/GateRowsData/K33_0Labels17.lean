module

public import Draft.Core.GateRowsData.K33_0Traces17
public import Draft.Core.GateRowsData.BicliqueRectangle235
public import Draft.Core.GateRowsData.BicliqueRectangle263
public import Draft.Core.GateRowsData.BicliqueRectangle265
public import Draft.Core.GateRowsData.BicliqueRectangle266
public import Draft.Core.GateRowsData.BicliqueRectangle290
public import Draft.Core.GateRowsData.BicliqueRectangle310
public import Draft.Core.GateRowsData.BicliqueRectangle313
public import Draft.Core.GateRowsData.BicliqueRectangle469
public import Draft.Core.GateRowsData.BicliqueRectangle712
public import Draft.Core.GateRowsData.BicliqueRectangle717
public import Draft.Core.GateRowsData.BicliqueRectangle723
public import Draft.Core.GateRowsData.BicliqueRectangle793
public import Draft.Core.GateRowsData.BicliqueRectangle987
public import Draft.Core.GateRowsData.BicliqueRectangle999
public import Draft.Core.GateRowsData.BicliqueRectangle1250
public import Draft.Core.GateRowsData.BicliqueRectangle1262
public import Draft.Core.GateRowsData.BicliqueRectangle1563
public import Draft.Core.GateRowsData.BicliqueRectangle1633
public import Draft.Core.GateRowsData.BicliqueRectangle1680
public import Draft.Core.GateRowsData.BicliqueRectangle1759
public import Draft.Core.GateRowsData.BicliqueRectangle1857
public import Draft.Core.GateRowsData.BicliqueRectangle1859
public import Draft.Core.GateRowsData.BicliqueRectangle1861
public import Draft.Core.GateRowsData.BicliqueRectangle1937
public import Draft.Core.GateRowsData.BicliqueRectangle1960
public import Draft.Core.GateRowsData.BicliqueRectangle1961
public import Draft.Core.GateRowsData.BicliqueRectangle1963
public import Draft.Core.GateRowsData.BicliqueRectangle1965
public import Draft.Core.GateRowsData.BicliqueRectangle1979
public import Draft.Core.GateRowsData.BicliqueRectangle1981
public import Draft.Core.GateRowsData.BicliqueRectangle1984
public import Draft.Core.GateRowsData.BicliqueRectangle2084
public import Draft.Core.GateRowsData.BicliqueRectangle2361
public import Draft.Core.GateRowsData.BicliqueRectangle2423
public import Draft.Core.GateRowsData.BicliqueRectangle2424
public import Draft.Core.GateRowsData.BicliqueRectangle2426
public import Draft.Core.GateRowsData.BicliqueRectangle2427
public import Draft.Core.GateRowsData.BicliqueRectangle2433
public import Draft.Core.GateRowsData.BicliqueRectangle2435
public import Draft.Core.GateRowsData.BicliqueRectangle2498
public import Draft.Core.GateRowsData.BicliqueRectangle2511
public import Draft.Core.GateRowsData.BicliqueRectangle2513
public import Draft.Core.GateRowsData.BicliqueRectangle2570
public import Draft.Core.GateRowsData.BicliqueRectangle2571
public import Draft.Core.GateRowsData.BicliqueRectangle2620
public import Draft.Core.GateRowsData.BicliqueRectangle2725
public import Draft.Core.GateRowsData.BicliqueRectangle3375

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels17

open K33_0Traces17 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r015030121,GateStar.Bank.r001123510,GateStar.Bank.r345330424,GateStar.Bank.r011123501,GateStar.Bank.r034543442,GateStar.Bank.r002113151,GateStar.Bank.r001132511,GateStar.Bank.r001123511,GateStar.Bank.r001231115,GateStar.Bank.r034413355,GateStar.Bank.r034413444,GateStar.Bank.r013401121,GateStar.Bank.r034413454,GateStar.Bank.r034413535,GateStar.Bank.r013401112,GateStar.Bank.r013401202,GateStar.Bank.r034341553,GateStar.Bank.r014230102,GateStar.Bank.r004131220,GateStar.Bank.r035413444,GateStar.Bank.r014230012,GateStar.Bank.r004120231,GateStar.Bank.r002140213,GateStar.Bank.r034431455,GateStar.Bank.r013041212,GateStar.Bank.r034431545,GateStar.Bank.r034453451,GateStar.Bank.r014131111,GateStar.Bank.r014131211,GateStar.Bank.r014131112,GateStar.Bank.r044413535,GateStar.Bank.r014131121,GateStar.Bank.r001123421,GateStar.Bank.r013202141,GateStar.Bank.r034543451,GateStar.Bank.r044413535,GateStar.Bank.r014231111,GateStar.Bank.r002113241,GateStar.Bank.r012401123,GateStar.Bank.r002123411,GateStar.Bank.r014032211,GateStar.Bank.r001131422,GateStar.Bank.r001132421,GateStar.Bank.r034453541,GateStar.Bank.r034443551,GateStar.Bank.r012131420,GateStar.Bank.r011113412,GateStar.Bank.r001113242,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels17
