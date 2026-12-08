import Draft.Core.GateRowsData.K33_0Traces18
import Draft.Core.GateRowsData.BicliqueRectangle240
import Draft.Core.GateRowsData.BicliqueRectangle244
import Draft.Core.GateRowsData.BicliqueRectangle261
import Draft.Core.GateRowsData.BicliqueRectangle346
import Draft.Core.GateRowsData.BicliqueRectangle387
import Draft.Core.GateRowsData.BicliqueRectangle389
import Draft.Core.GateRowsData.BicliqueRectangle490
import Draft.Core.GateRowsData.BicliqueRectangle583
import Draft.Core.GateRowsData.BicliqueRectangle584
import Draft.Core.GateRowsData.BicliqueRectangle624
import Draft.Core.GateRowsData.BicliqueRectangle633
import Draft.Core.GateRowsData.BicliqueRectangle708
import Draft.Core.GateRowsData.BicliqueRectangle800
import Draft.Core.GateRowsData.BicliqueRectangle918
import Draft.Core.GateRowsData.BicliqueRectangle919
import Draft.Core.GateRowsData.BicliqueRectangle921
import Draft.Core.GateRowsData.BicliqueRectangle978
import Draft.Core.GateRowsData.BicliqueRectangle985
import Draft.Core.GateRowsData.BicliqueRectangle991
import Draft.Core.GateRowsData.BicliqueRectangle1224
import Draft.Core.GateRowsData.BicliqueRectangle1225
import Draft.Core.GateRowsData.BicliqueRectangle1261
import Draft.Core.GateRowsData.BicliqueRectangle1378
import Draft.Core.GateRowsData.BicliqueRectangle1565
import Draft.Core.GateRowsData.BicliqueRectangle1640
import Draft.Core.GateRowsData.BicliqueRectangle1950
import Draft.Core.GateRowsData.BicliqueRectangle1959
import Draft.Core.GateRowsData.BicliqueRectangle1976
import Draft.Core.GateRowsData.BicliqueRectangle1977
import Draft.Core.GateRowsData.BicliqueRectangle1978
import Draft.Core.GateRowsData.BicliqueRectangle2272
import Draft.Core.GateRowsData.BicliqueRectangle2572
import Draft.Core.GateRowsData.BicliqueRectangle2982
import Draft.Core.GateRowsData.BicliqueRectangle3016
import Draft.Core.GateRowsData.BicliqueRectangle3027
import Draft.Core.GateRowsData.BicliqueRectangle3028
import Draft.Core.GateRowsData.BicliqueRectangle3075
import Draft.Core.GateRowsData.BicliqueRectangle3090
import Draft.Core.GateRowsData.BicliqueRectangle3092
import Draft.Core.GateRowsData.BicliqueRectangle3095
import Draft.Core.GateRowsData.BicliqueRectangle3101
import Draft.Core.GateRowsData.BicliqueRectangle3120

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels18

open K33_0Traces18 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r011123402,GateStar.Bank.r001123412,GateStar.Bank.r034543541,GateStar.Bank.r134344550,GateStar.Bank.r002113142,GateStar.Bank.r133413355,GateStar.Bank.r004041111,GateStar.Bank.r133413445,GateStar.Bank.r004041121,GateStar.Bank.r002040412,GateStar.Bank.r004041112,GateStar.Bank.r024000421,GateStar.Bank.r011104410,GateStar.Bank.r014140201,GateStar.Bank.r014140102,GateStar.Bank.r133344414,GateStar.Bank.r004120411,GateStar.Bank.r134343414,GateStar.Bank.r014140111,GateStar.Bank.r001240114,GateStar.Bank.r004110241,GateStar.Bank.r001140214,GateStar.Bank.r133413355,GateStar.Bank.r014140102,GateStar.Bank.r002014240,GateStar.Bank.r004120141,GateStar.Bank.r134353414,GateStar.Bank.r002040214,GateStar.Bank.r002140412,GateStar.Bank.r014041111,GateStar.Bank.r134431454,GateStar.Bank.r001141412,GateStar.Bank.r002140412,GateStar.Bank.r001141412,GateStar.Bank.r124000421,GateStar.Bank.r011104411,GateStar.Bank.r012140411,GateStar.Bank.r134443451,GateStar.Bank.r011401114,GateStar.Bank.r012410141,GateStar.Bank.r001114141,GateStar.Bank.r014111141,GateStar.Bank.r001114241,GateStar.Bank.r134344451,GateStar.Bank.r001141214,GateStar.Bank.r002140412,GateStar.Bank.r134443451,GateStar.Bank.r002014241,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels18
