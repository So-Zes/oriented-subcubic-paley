import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs002N
import Draft.Core.GateRowsData.Hubs014F
import Draft.Core.GateRowsData.Hubs241F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F584

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs014F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F584
