module

public import Draft.Core.GateRowsData.K33_1Traces18
public import Draft.Core.GateRowsData.BicliqueRectangle136
public import Draft.Core.GateRowsData.BicliqueRectangle142
public import Draft.Core.GateRowsData.BicliqueRectangle144
public import Draft.Core.GateRowsData.BicliqueRectangle186
public import Draft.Core.GateRowsData.BicliqueRectangle188
public import Draft.Core.GateRowsData.BicliqueRectangle190
public import Draft.Core.GateRowsData.BicliqueRectangle204
public import Draft.Core.GateRowsData.BicliqueRectangle206
public import Draft.Core.GateRowsData.BicliqueRectangle397
public import Draft.Core.GateRowsData.BicliqueRectangle405
public import Draft.Core.GateRowsData.BicliqueRectangle414
public import Draft.Core.GateRowsData.BicliqueRectangle421
public import Draft.Core.GateRowsData.BicliqueRectangle425
public import Draft.Core.GateRowsData.BicliqueRectangle531
public import Draft.Core.GateRowsData.BicliqueRectangle536
public import Draft.Core.GateRowsData.BicliqueRectangle541
public import Draft.Core.GateRowsData.BicliqueRectangle543
public import Draft.Core.GateRowsData.BicliqueRectangle662
public import Draft.Core.GateRowsData.BicliqueRectangle671
public import Draft.Core.GateRowsData.BicliqueRectangle882
public import Draft.Core.GateRowsData.BicliqueRectangle952
public import Draft.Core.GateRowsData.BicliqueRectangle1065
public import Draft.Core.GateRowsData.BicliqueRectangle1066
public import Draft.Core.GateRowsData.BicliqueRectangle1072
public import Draft.Core.GateRowsData.BicliqueRectangle1424
public import Draft.Core.GateRowsData.BicliqueRectangle1588
public import Draft.Core.GateRowsData.BicliqueRectangle1592
public import Draft.Core.GateRowsData.BicliqueRectangle1638
public import Draft.Core.GateRowsData.BicliqueRectangle1905
public import Draft.Core.GateRowsData.BicliqueRectangle2013
public import Draft.Core.GateRowsData.BicliqueRectangle2060
public import Draft.Core.GateRowsData.BicliqueRectangle2065
public import Draft.Core.GateRowsData.BicliqueRectangle2076
public import Draft.Core.GateRowsData.BicliqueRectangle2080
public import Draft.Core.GateRowsData.BicliqueRectangle2311
public import Draft.Core.GateRowsData.BicliqueRectangle2324
public import Draft.Core.GateRowsData.BicliqueRectangle2764
public import Draft.Core.GateRowsData.BicliqueRectangle2769
public import Draft.Core.GateRowsData.BicliqueRectangle2972
public import Draft.Core.GateRowsData.BicliqueRectangle3179
public import Draft.Core.GateRowsData.BicliqueRectangle3226
public import Draft.Core.GateRowsData.BicliqueRectangle3227
public import Draft.Core.GateRowsData.BicliqueRectangle3229
public import Draft.Core.GateRowsData.BicliqueRectangle3230
public import Draft.Core.GateRowsData.BicliqueRectangle3243
public import Draft.Core.GateRowsData.BicliqueRectangle3244

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_1Labels18

open K33_1Traces18 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001143151,GateStar.Bank.r001051243,GateStar.Bank.r012403501,GateStar.Bank.r002043151,GateStar.Bank.r001054213,GateStar.Bank.r014334523,GateStar.Bank.r013434523,GateStar.Bank.r001143052,GateStar.Bank.r004054210,GateStar.Bank.r001440052,GateStar.Bank.r233335114,GateStar.Bank.r001051441,GateStar.Bank.r025000414,GateStar.Bank.r233334115,GateStar.Bank.r015000424,GateStar.Bank.r005044210,GateStar.Bank.r011404510,GateStar.Bank.r001044250,GateStar.Bank.r005110144,GateStar.Bank.r001150144,GateStar.Bank.r233334151,GateStar.Bank.r005044120,GateStar.Bank.r002044150,GateStar.Bank.r233335141,GateStar.Bank.r002440150,GateStar.Bank.r001440151,GateStar.Bank.r001150441,GateStar.Bank.r144000115,GateStar.Bank.r015000244,GateStar.Bank.r001450411,GateStar.Bank.r001044151,GateStar.Bank.r001054114,GateStar.Bank.r045000241,GateStar.Bank.r001440250,GateStar.Bank.r025000144,GateStar.Bank.r045000142,GateStar.Bank.r001051540,GateStar.Bank.r233334124,GateStar.Bank.r015000514,GateStar.Bank.r001051540,GateStar.Bank.r001045150,GateStar.Bank.r233334142,GateStar.Bank.r001150540,GateStar.Bank.r123333244,GateStar.Bank.r015000154,GateStar.Bank.r123333244,GateStar.Bank.r012300451,GateStar.Bank.r012300415,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[9]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_1Labels18
