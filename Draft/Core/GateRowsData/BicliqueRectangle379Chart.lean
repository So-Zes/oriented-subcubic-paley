import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs140F
import Draft.Core.GateRowsData.Hubs521F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F379

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs521F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F379
