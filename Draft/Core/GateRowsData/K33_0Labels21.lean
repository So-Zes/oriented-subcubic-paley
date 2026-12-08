import Draft.Core.GateRowsData.K33_0Traces21
import Draft.Core.GateRowsData.BicliqueRectangle25
import Draft.Core.GateRowsData.BicliqueRectangle240
import Draft.Core.GateRowsData.BicliqueRectangle281
import Draft.Core.GateRowsData.BicliqueRectangle470
import Draft.Core.GateRowsData.BicliqueRectangle490
import Draft.Core.GateRowsData.BicliqueRectangle719
import Draft.Core.GateRowsData.BicliqueRectangle723
import Draft.Core.GateRowsData.BicliqueRectangle886
import Draft.Core.GateRowsData.BicliqueRectangle896
import Draft.Core.GateRowsData.BicliqueRectangle900
import Draft.Core.GateRowsData.BicliqueRectangle906
import Draft.Core.GateRowsData.BicliqueRectangle913
import Draft.Core.GateRowsData.BicliqueRectangle915
import Draft.Core.GateRowsData.BicliqueRectangle918
import Draft.Core.GateRowsData.BicliqueRectangle921
import Draft.Core.GateRowsData.BicliqueRectangle981
import Draft.Core.GateRowsData.BicliqueRectangle985
import Draft.Core.GateRowsData.BicliqueRectangle991
import Draft.Core.GateRowsData.BicliqueRectangle1221
import Draft.Core.GateRowsData.BicliqueRectangle1225
import Draft.Core.GateRowsData.BicliqueRectangle1238
import Draft.Core.GateRowsData.BicliqueRectangle1300
import Draft.Core.GateRowsData.BicliqueRectangle1302
import Draft.Core.GateRowsData.BicliqueRectangle1378
import Draft.Core.GateRowsData.BicliqueRectangle1565
import Draft.Core.GateRowsData.BicliqueRectangle1640
import Draft.Core.GateRowsData.BicliqueRectangle1683
import Draft.Core.GateRowsData.BicliqueRectangle1959
import Draft.Core.GateRowsData.BicliqueRectangle1963
import Draft.Core.GateRowsData.BicliqueRectangle1977
import Draft.Core.GateRowsData.BicliqueRectangle2380
import Draft.Core.GateRowsData.BicliqueRectangle2418
import Draft.Core.GateRowsData.BicliqueRectangle2457
import Draft.Core.GateRowsData.BicliqueRectangle2500
import Draft.Core.GateRowsData.BicliqueRectangle2532
import Draft.Core.GateRowsData.BicliqueRectangle2560
import Draft.Core.GateRowsData.BicliqueRectangle2669
import Draft.Core.GateRowsData.BicliqueRectangle2689
import Draft.Core.GateRowsData.BicliqueRectangle2719
import Draft.Core.GateRowsData.BicliqueRectangle2856
import Draft.Core.GateRowsData.BicliqueRectangle3016
import Draft.Core.GateRowsData.BicliqueRectangle3028
import Draft.Core.GateRowsData.BicliqueRectangle3075
import Draft.Core.GateRowsData.BicliqueRectangle3090
import Draft.Core.GateRowsData.BicliqueRectangle3095

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels21

open K33_0Traces21 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r014131121,GateStar.Bank.r011213141,GateStar.Bank.r002123411,GateStar.Bank.r034354541,GateStar.Bank.r034344551,GateStar.Bank.r035453441,GateStar.Bank.r044344514,GateStar.Bank.r001131224,GateStar.Bank.r035543441,GateStar.Bank.r001231124,GateStar.Bank.r034531454,GateStar.Bank.r034444541,GateStar.Bank.r034434551,GateStar.Bank.r011213411,GateStar.Bank.r011113142,GateStar.Bank.r002123141,GateStar.Bank.r013042112,GateStar.Bank.r034534541,GateStar.Bank.r055433414,GateStar.Bank.r133344414,GateStar.Bank.r004120411,GateStar.Bank.r004120141,GateStar.Bank.r004011411,GateStar.Bank.r004021411,GateStar.Bank.r004011141,GateStar.Bank.r004111141,GateStar.Bank.r004021141,GateStar.Bank.r004011421,GateStar.Bank.r001014421,GateStar.Bank.r004041111,GateStar.Bank.r133413445,GateStar.Bank.r134343414,GateStar.Bank.r014140111,GateStar.Bank.r134353414,GateStar.Bank.r004011141,GateStar.Bank.r004111141,GateStar.Bank.r011104141,GateStar.Bank.r004011241,GateStar.Bank.r004041121,GateStar.Bank.r001240114,GateStar.Bank.r004021141,GateStar.Bank.r011401114,GateStar.Bank.r012410141,GateStar.Bank.r134344451,GateStar.Bank.r011104411,GateStar.Bank.r012140411,GateStar.Bank.r001114141,GateStar.Bank.r014111141,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels21
