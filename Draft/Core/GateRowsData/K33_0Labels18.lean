module

public import Draft.Core.GateRowsData.K33_0Traces18
public import Draft.Core.GateRowsData.BicliqueRectangle240
public import Draft.Core.GateRowsData.BicliqueRectangle244
public import Draft.Core.GateRowsData.BicliqueRectangle261
public import Draft.Core.GateRowsData.BicliqueRectangle346
public import Draft.Core.GateRowsData.BicliqueRectangle387
public import Draft.Core.GateRowsData.BicliqueRectangle389
public import Draft.Core.GateRowsData.BicliqueRectangle490
public import Draft.Core.GateRowsData.BicliqueRectangle583
public import Draft.Core.GateRowsData.BicliqueRectangle584
public import Draft.Core.GateRowsData.BicliqueRectangle624
public import Draft.Core.GateRowsData.BicliqueRectangle633
public import Draft.Core.GateRowsData.BicliqueRectangle708
public import Draft.Core.GateRowsData.BicliqueRectangle800
public import Draft.Core.GateRowsData.BicliqueRectangle918
public import Draft.Core.GateRowsData.BicliqueRectangle919
public import Draft.Core.GateRowsData.BicliqueRectangle921
public import Draft.Core.GateRowsData.BicliqueRectangle978
public import Draft.Core.GateRowsData.BicliqueRectangle985
public import Draft.Core.GateRowsData.BicliqueRectangle991
public import Draft.Core.GateRowsData.BicliqueRectangle1224
public import Draft.Core.GateRowsData.BicliqueRectangle1225
public import Draft.Core.GateRowsData.BicliqueRectangle1261
public import Draft.Core.GateRowsData.BicliqueRectangle1378
public import Draft.Core.GateRowsData.BicliqueRectangle1565
public import Draft.Core.GateRowsData.BicliqueRectangle1640
public import Draft.Core.GateRowsData.BicliqueRectangle1950
public import Draft.Core.GateRowsData.BicliqueRectangle1959
public import Draft.Core.GateRowsData.BicliqueRectangle1976
public import Draft.Core.GateRowsData.BicliqueRectangle1977
public import Draft.Core.GateRowsData.BicliqueRectangle1978
public import Draft.Core.GateRowsData.BicliqueRectangle2272
public import Draft.Core.GateRowsData.BicliqueRectangle2572
public import Draft.Core.GateRowsData.BicliqueRectangle2982
public import Draft.Core.GateRowsData.BicliqueRectangle3016
public import Draft.Core.GateRowsData.BicliqueRectangle3027
public import Draft.Core.GateRowsData.BicliqueRectangle3028
public import Draft.Core.GateRowsData.BicliqueRectangle3075
public import Draft.Core.GateRowsData.BicliqueRectangle3090
public import Draft.Core.GateRowsData.BicliqueRectangle3092
public import Draft.Core.GateRowsData.BicliqueRectangle3095
public import Draft.Core.GateRowsData.BicliqueRectangle3101
public import Draft.Core.GateRowsData.BicliqueRectangle3120

@[expose] public section

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels18

open K33_0Traces18 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011123402,GateStar.Bank.r001123412,GateStar.Bank.r034543541,GateStar.Bank.r134344550,GateStar.Bank.r002113142,GateStar.Bank.r133413355,GateStar.Bank.r004041111,GateStar.Bank.r133413445,GateStar.Bank.r004041121,GateStar.Bank.r002040412,GateStar.Bank.r004041112,GateStar.Bank.r024000421,GateStar.Bank.r011104410,GateStar.Bank.r014140201,GateStar.Bank.r014140102,GateStar.Bank.r133344414,GateStar.Bank.r004120411,GateStar.Bank.r134343414,GateStar.Bank.r014140111,GateStar.Bank.r001240114,GateStar.Bank.r004110241,GateStar.Bank.r001140214,GateStar.Bank.r133413355,GateStar.Bank.r014140102,GateStar.Bank.r002014240,GateStar.Bank.r004120141,GateStar.Bank.r134353414,GateStar.Bank.r002040214,GateStar.Bank.r002140412,GateStar.Bank.r014041111,GateStar.Bank.r134431454,GateStar.Bank.r001141412,GateStar.Bank.r002140412,GateStar.Bank.r001141412,GateStar.Bank.r124000421,GateStar.Bank.r011104411,GateStar.Bank.r012140411,GateStar.Bank.r134443451,GateStar.Bank.r011401114,GateStar.Bank.r012410141,GateStar.Bank.r001114141,GateStar.Bank.r014111141,GateStar.Bank.r001114241,GateStar.Bank.r134344451,GateStar.Bank.r001141214,GateStar.Bank.r002140412,GateStar.Bank.r134443451,GateStar.Bank.r002014241,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels18
