module

public import Draft.Core.GateRowsData.K33_0Traces33
public import Draft.Core.GateRowsData.BicliqueRectangle8
public import Draft.Core.GateRowsData.BicliqueRectangle13
public import Draft.Core.GateRowsData.BicliqueRectangle74
public import Draft.Core.GateRowsData.BicliqueRectangle96
public import Draft.Core.GateRowsData.BicliqueRectangle104
public import Draft.Core.GateRowsData.BicliqueRectangle117
public import Draft.Core.GateRowsData.BicliqueRectangle120
public import Draft.Core.GateRowsData.BicliqueRectangle151
public import Draft.Core.GateRowsData.BicliqueRectangle167
public import Draft.Core.GateRowsData.BicliqueRectangle181
public import Draft.Core.GateRowsData.BicliqueRectangle235
public import Draft.Core.GateRowsData.BicliqueRectangle241
public import Draft.Core.GateRowsData.BicliqueRectangle249
public import Draft.Core.GateRowsData.BicliqueRectangle281
public import Draft.Core.GateRowsData.BicliqueRectangle290
public import Draft.Core.GateRowsData.BicliqueRectangle304
public import Draft.Core.GateRowsData.BicliqueRectangle337
public import Draft.Core.GateRowsData.BicliqueRectangle365
public import Draft.Core.GateRowsData.BicliqueRectangle385
public import Draft.Core.GateRowsData.BicliqueRectangle390
public import Draft.Core.GateRowsData.BicliqueRectangle420
public import Draft.Core.GateRowsData.BicliqueRectangle477
public import Draft.Core.GateRowsData.BicliqueRectangle498
public import Draft.Core.GateRowsData.BicliqueRectangle618
public import Draft.Core.GateRowsData.BicliqueRectangle634
public import Draft.Core.GateRowsData.BicliqueRectangle802
public import Draft.Core.GateRowsData.BicliqueRectangle887
public import Draft.Core.GateRowsData.BicliqueRectangle901
public import Draft.Core.GateRowsData.BicliqueRectangle1124
public import Draft.Core.GateRowsData.BicliqueRectangle1167
public import Draft.Core.GateRowsData.BicliqueRectangle1226
public import Draft.Core.GateRowsData.BicliqueRectangle1322
public import Draft.Core.GateRowsData.BicliqueRectangle1385
public import Draft.Core.GateRowsData.BicliqueRectangle2072
public import Draft.Core.GateRowsData.BicliqueRectangle2269
public import Draft.Core.GateRowsData.BicliqueRectangle2326
public import Draft.Core.GateRowsData.BicliqueRectangle2380
public import Draft.Core.GateRowsData.BicliqueRectangle2457
public import Draft.Core.GateRowsData.BicliqueRectangle2498
public import Draft.Core.GateRowsData.BicliqueRectangle2897
public import Draft.Core.GateRowsData.BicliqueRectangle3020
public import Draft.Core.GateRowsData.BicliqueRectangle3208
public import Draft.Core.GateRowsData.BicliqueRectangle3209
public import Draft.Core.GateRowsData.BicliqueRectangle3210

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels33

open K33_0Traces33 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001132124,GateStar.Bank.r001231421,GateStar.Bank.r001132124,GateStar.Bank.r001123142,GateStar.Bank.r002040421,GateStar.Bank.r133344514,GateStar.Bank.r002040124,GateStar.Bank.r004011412,GateStar.Bank.r004011142,GateStar.Bank.r001041421,GateStar.Bank.r001140124,GateStar.Bank.r004011142,GateStar.Bank.r024000412,GateStar.Bank.r002140421,GateStar.Bank.r011401214,GateStar.Bank.r001042214,GateStar.Bank.r011104412,GateStar.Bank.r001114142,GateStar.Bank.r001014242,GateStar.Bank.r001141421,GateStar.Bank.r001141124,GateStar.Bank.r001114142,GateStar.Bank.r145333451,GateStar.Bank.r001240421,GateStar.Bank.r001042124,GateStar.Bank.r001024142,GateStar.Bank.r145333541,GateStar.Bank.r001050421,GateStar.Bank.r001050124,GateStar.Bank.r015000412,GateStar.Bank.r001150421,GateStar.Bank.r001051124,GateStar.Bank.r001014152,GateStar.Bank.r145333442,GateStar.Bank.r034344551,GateStar.Bank.r034443551,GateStar.Bank.r034434551,GateStar.Bank.r001131422,GateStar.Bank.r001131224,GateStar.Bank.r001113242,GateStar.Bank.r001140422,GateStar.Bank.r001041224,GateStar.Bank.r001014242,GateStar.Bank.r114000242,GateStar.Bank.r025030111,GateStar.Bank.r011301250,GateStar.Bank.r011013502,GateStar.Bank.r011103052,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels33
