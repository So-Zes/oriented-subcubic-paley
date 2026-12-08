import Draft.Core.GateFastProducts
import Draft.Core.GateRowsData.Hubs000F
import Draft.Core.GateRowsData.Hubs114N
import Draft.Core.GateRowsData.Hubs152F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2894

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs000F.chart Hubs152F.chart
abbrev Covered := Masks.Cover ⟨392,1,33614⟩ table

end Seven.GateStar.Joint.F2894
