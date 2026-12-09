module

public import Draft.Core.GateRowsData.K33_0Traces3
public import Draft.Core.GateRowsData.BicliqueRectangle69
public import Draft.Core.GateRowsData.BicliqueRectangle438
public import Draft.Core.GateRowsData.BicliqueRectangle571
public import Draft.Core.GateRowsData.BicliqueRectangle577
public import Draft.Core.GateRowsData.BicliqueRectangle793
public import Draft.Core.GateRowsData.BicliqueRectangle983
public import Draft.Core.GateRowsData.BicliqueRectangle987
public import Draft.Core.GateRowsData.BicliqueRectangle993
public import Draft.Core.GateRowsData.BicliqueRectangle994
public import Draft.Core.GateRowsData.BicliqueRectangle996
public import Draft.Core.GateRowsData.BicliqueRectangle998
public import Draft.Core.GateRowsData.BicliqueRectangle999
public import Draft.Core.GateRowsData.BicliqueRectangle1034
public import Draft.Core.GateRowsData.BicliqueRectangle1035
public import Draft.Core.GateRowsData.BicliqueRectangle1077
public import Draft.Core.GateRowsData.BicliqueRectangle1145
public import Draft.Core.GateRowsData.BicliqueRectangle1274
public import Draft.Core.GateRowsData.BicliqueRectangle1277
public import Draft.Core.GateRowsData.BicliqueRectangle1279
public import Draft.Core.GateRowsData.BicliqueRectangle1341
public import Draft.Core.GateRowsData.BicliqueRectangle1345
public import Draft.Core.GateRowsData.BicliqueRectangle1489
public import Draft.Core.GateRowsData.BicliqueRectangle1888
public import Draft.Core.GateRowsData.BicliqueRectangle1979
public import Draft.Core.GateRowsData.BicliqueRectangle1981
public import Draft.Core.GateRowsData.BicliqueRectangle2360
public import Draft.Core.GateRowsData.BicliqueRectangle2361
public import Draft.Core.GateRowsData.BicliqueRectangle2427
public import Draft.Core.GateRowsData.BicliqueRectangle2577
public import Draft.Core.GateRowsData.BicliqueRectangle2578
public import Draft.Core.GateRowsData.BicliqueRectangle2592
public import Draft.Core.GateRowsData.BicliqueRectangle2593
public import Draft.Core.GateRowsData.BicliqueRectangle2611
public import Draft.Core.GateRowsData.BicliqueRectangle2620
public import Draft.Core.GateRowsData.BicliqueRectangle2637
public import Draft.Core.GateRowsData.BicliqueRectangle2639
public import Draft.Core.GateRowsData.BicliqueRectangle2646
public import Draft.Core.GateRowsData.BicliqueRectangle2662
public import Draft.Core.GateRowsData.BicliqueRectangle2679
public import Draft.Core.GateRowsData.BicliqueRectangle3367
public import Draft.Core.GateRowsData.BicliqueRectangle3381

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels3

open K33_0Traces3 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011203132,GateStar.Bank.r004230120,GateStar.Bank.r035313444,GateStar.Bank.r035313543,GateStar.Bank.r035313543,GateStar.Bank.r013410102,GateStar.Bank.r004131220,GateStar.Bank.r004120231,GateStar.Bank.r034341553,GateStar.Bank.r035413444,GateStar.Bank.r002140213,GateStar.Bank.r014230102,GateStar.Bank.r014230012,GateStar.Bank.r004131121,GateStar.Bank.r035533414,GateStar.Bank.r034341544,GateStar.Bank.r035443414,GateStar.Bank.r035353414,GateStar.Bank.r035433415,GateStar.Bank.r035343415,GateStar.Bank.r004120132,GateStar.Bank.r011302240,GateStar.Bank.r011203042,GateStar.Bank.r035433514,GateStar.Bank.r001230124,GateStar.Bank.r005130120,GateStar.Bank.r002013510,GateStar.Bank.r001023510,GateStar.Bank.r011023501,GateStar.Bank.r011302150,GateStar.Bank.r011203051,GateStar.Bank.r035433424,GateStar.Bank.r035343424,GateStar.Bank.r035313444,GateStar.Bank.r004230120,GateStar.Bank.r035313543,GateStar.Bank.r012030412,GateStar.Bank.r004131111,GateStar.Bank.r004131211,GateStar.Bank.r004131112,GateStar.Bank.r004131220,GateStar.Bank.r004131121,GateStar.Bank.r035433415,GateStar.Bank.r355303144,GateStar.Bank.r345330154,GateStar.Bank.r034413535,GateStar.Bank.r004231111,GateStar.Bank.r002013421,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels3
