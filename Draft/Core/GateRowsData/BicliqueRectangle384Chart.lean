import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs115F
import Draft.Core.GateRowsData.Hubs141F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F384

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs141F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨2,2744,9604⟩ table

end Seven.GateStar.Joint.F384
