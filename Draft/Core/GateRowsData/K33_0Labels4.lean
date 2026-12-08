import Draft.Core.GateRowsData.K33_0Traces4
import Draft.Core.GateRowsData.BicliqueRectangle25
import Draft.Core.GateRowsData.BicliqueRectangle568
import Draft.Core.GateRowsData.BicliqueRectangle622
import Draft.Core.GateRowsData.BicliqueRectangle624
import Draft.Core.GateRowsData.BicliqueRectangle633
import Draft.Core.GateRowsData.BicliqueRectangle634
import Draft.Core.GateRowsData.BicliqueRectangle885
import Draft.Core.GateRowsData.BicliqueRectangle886
import Draft.Core.GateRowsData.BicliqueRectangle896
import Draft.Core.GateRowsData.BicliqueRectangle899
import Draft.Core.GateRowsData.BicliqueRectangle900
import Draft.Core.GateRowsData.BicliqueRectangle906
import Draft.Core.GateRowsData.BicliqueRectangle913
import Draft.Core.GateRowsData.BicliqueRectangle915
import Draft.Core.GateRowsData.BicliqueRectangle918
import Draft.Core.GateRowsData.BicliqueRectangle919
import Draft.Core.GateRowsData.BicliqueRectangle921
import Draft.Core.GateRowsData.BicliqueRectangle926
import Draft.Core.GateRowsData.BicliqueRectangle963
import Draft.Core.GateRowsData.BicliqueRectangle974
import Draft.Core.GateRowsData.BicliqueRectangle978
import Draft.Core.GateRowsData.BicliqueRectangle981
import Draft.Core.GateRowsData.BicliqueRectangle983
import Draft.Core.GateRowsData.BicliqueRectangle985
import Draft.Core.GateRowsData.BicliqueRectangle987
import Draft.Core.GateRowsData.BicliqueRectangle991
import Draft.Core.GateRowsData.BicliqueRectangle1011
import Draft.Core.GateRowsData.BicliqueRectangle1012
import Draft.Core.GateRowsData.BicliqueRectangle1013
import Draft.Core.GateRowsData.BicliqueRectangle1015
import Draft.Core.GateRowsData.BicliqueRectangle1016
import Draft.Core.GateRowsData.BicliqueRectangle1017
import Draft.Core.GateRowsData.BicliqueRectangle1451
import Draft.Core.GateRowsData.BicliqueRectangle1490
import Draft.Core.GateRowsData.BicliqueRectangle1505
import Draft.Core.GateRowsData.BicliqueRectangle2272
import Draft.Core.GateRowsData.BicliqueRectangle2452
import Draft.Core.GateRowsData.BicliqueRectangle2646
import Draft.Core.GateRowsData.BicliqueRectangle2679
import Draft.Core.GateRowsData.BicliqueRectangle2983
import Draft.Core.GateRowsData.BicliqueRectangle3016
import Draft.Core.GateRowsData.BicliqueRectangle3027
import Draft.Core.GateRowsData.BicliqueRectangle3028
import Draft.Core.GateRowsData.BicliqueRectangle3037

/-! # Restoring the labels of each verified six-vertex frame -/

namespace Seven.GateSheet.K33_0Labels4

open K33_0Traces4 GateBits

theorem labels : ∀ r ∈ rows, r.HasLabels := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨GateStar.Bank.r004120231,GateStar.Bank.r035533414,GateStar.Bank.r012030421,GateStar.Bank.r012031420,GateStar.Bank.r034434514,GateStar.Bank.r004120132,GateStar.Bank.r035433514,GateStar.Bank.r012003412,GateStar.Bank.r004110232,GateStar.Bank.r002013412,GateStar.Bank.r004011410,GateStar.Bank.r004140201,GateStar.Bank.r004140102,GateStar.Bank.r004110140,GateStar.Bank.r004140210,GateStar.Bank.r004011140,GateStar.Bank.r133314444,GateStar.Bank.r004140012,GateStar.Bank.r004140120,GateStar.Bank.r004140021,GateStar.Bank.r004140102,GateStar.Bank.r004140120,GateStar.Bank.r133434351,GateStar.Bank.r002040204,GateStar.Bank.r002040412,GateStar.Bank.r004041111,GateStar.Bank.r133413445,GateStar.Bank.r004041112,GateStar.Bank.r133413355,GateStar.Bank.r004041121,GateStar.Bank.r024000421,GateStar.Bank.r004011411,GateStar.Bank.r004021411,GateStar.Bank.r004011421,GateStar.Bank.r133344414,GateStar.Bank.r004120411,GateStar.Bank.r004011141,GateStar.Bank.r004111141,GateStar.Bank.r001014421,GateStar.Bank.r004120141,GateStar.Bank.r004021141,GateStar.Bank.r002040412,GateStar.Bank.r004011421,GateStar.Bank.r004110241,GateStar.Bank.r004011241,GateStar.Bank.r002040214,GateStar.Bank.r002040421,GateStar.Bank.r004042210,fun _ absent => by cases absent⟩

theorem complete : ∀ w ∈ codes, Covered models[8]! w :=
  fun _ member => covered valid labels member

end Seven.GateSheet.K33_0Labels4
