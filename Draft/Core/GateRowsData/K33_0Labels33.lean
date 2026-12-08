import Draft.Core.GateRowsData.K33_0Traces33
import Draft.Core.GateRowsData.BicliqueRectangle8
import Draft.Core.GateRowsData.BicliqueRectangle13
import Draft.Core.GateRowsData.BicliqueRectangle74
import Draft.Core.GateRowsData.BicliqueRectangle96
import Draft.Core.GateRowsData.BicliqueRectangle104
import Draft.Core.GateRowsData.BicliqueRectangle117
import Draft.Core.GateRowsData.BicliqueRectangle120
import Draft.Core.GateRowsData.BicliqueRectangle151
import Draft.Core.GateRowsData.BicliqueRectangle167
import Draft.Core.GateRowsData.BicliqueRectangle181
import Draft.Core.GateRowsData.BicliqueRectangle235
import Draft.Core.GateRowsData.BicliqueRectangle241
import Draft.Core.GateRowsData.BicliqueRectangle249
import Draft.Core.GateRowsData.BicliqueRectangle281
import Draft.Core.GateRowsData.BicliqueRectangle290
import Draft.Core.GateRowsData.BicliqueRectangle304
import Draft.Core.GateRowsData.BicliqueRectangle337
import Draft.Core.GateRowsData.BicliqueRectangle365
import Draft.Core.GateRowsData.BicliqueRectangle385
import Draft.Core.GateRowsData.BicliqueRectangle390
import Draft.Core.GateRowsData.BicliqueRectangle420
import Draft.Core.GateRowsData.BicliqueRectangle477
import Draft.Core.GateRowsData.BicliqueRectangle498
import Draft.Core.GateRowsData.BicliqueRectangle618
import Draft.Core.GateRowsData.BicliqueRectangle634
import Draft.Core.GateRowsData.BicliqueRectangle802
import Draft.Core.GateRowsData.BicliqueRectangle887
import Draft.Core.GateRowsData.BicliqueRectangle901
import Draft.Core.GateRowsData.BicliqueRectangle1124
import Draft.Core.GateRowsData.BicliqueRectangle1167
import Draft.Core.GateRowsData.BicliqueRectangle1226
import Draft.Core.GateRowsData.BicliqueRectangle1322
import Draft.Core.GateRowsData.BicliqueRectangle1385
import Draft.Core.GateRowsData.BicliqueRectangle2072
import Draft.Core.GateRowsData.BicliqueRectangle2269
import Draft.Core.GateRowsData.BicliqueRectangle2326
import Draft.Core.GateRowsData.BicliqueRectangle2380
import Draft.Core.GateRowsData.BicliqueRectangle2457
import Draft.Core.GateRowsData.BicliqueRectangle2498
import Draft.Core.GateRowsData.BicliqueRectangle2897
import Draft.Core.GateRowsData.BicliqueRectangle3020
import Draft.Core.GateRowsData.BicliqueRectangle3208
import Draft.Core.GateRowsData.BicliqueRectangle3209
import Draft.Core.GateRowsData.BicliqueRectangle3210

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels33

open K33_0Traces33 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r001132124,GateStar.Bank.r001231421,GateStar.Bank.r001132124,GateStar.Bank.r001123142,GateStar.Bank.r002040421,GateStar.Bank.r133344514,GateStar.Bank.r002040124,GateStar.Bank.r004011412,GateStar.Bank.r004011142,GateStar.Bank.r001041421,GateStar.Bank.r001140124,GateStar.Bank.r004011142,GateStar.Bank.r024000412,GateStar.Bank.r002140421,GateStar.Bank.r011401214,GateStar.Bank.r001042214,GateStar.Bank.r011104412,GateStar.Bank.r001114142,GateStar.Bank.r001014242,GateStar.Bank.r001141421,GateStar.Bank.r001141124,GateStar.Bank.r001114142,GateStar.Bank.r145333451,GateStar.Bank.r001240421,GateStar.Bank.r001042124,GateStar.Bank.r001024142,GateStar.Bank.r145333541,GateStar.Bank.r001050421,GateStar.Bank.r001050124,GateStar.Bank.r015000412,GateStar.Bank.r001150421,GateStar.Bank.r001051124,GateStar.Bank.r001014152,GateStar.Bank.r145333442,GateStar.Bank.r034344551,GateStar.Bank.r034443551,GateStar.Bank.r034434551,GateStar.Bank.r001131422,GateStar.Bank.r001131224,GateStar.Bank.r001113242,GateStar.Bank.r001140422,GateStar.Bank.r001041224,GateStar.Bank.r001014242,GateStar.Bank.r114000242,GateStar.Bank.r025030111,GateStar.Bank.r011301250,GateStar.Bank.r011013502,GateStar.Bank.r011103052,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels33
