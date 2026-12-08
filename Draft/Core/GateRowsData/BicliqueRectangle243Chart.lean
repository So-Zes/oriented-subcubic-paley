import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs114F
import Draft.Core.GateRowsData.Hubs151F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F243

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs114F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,2744,9604⟩ table

end Seven.GateStar.Joint.F243
