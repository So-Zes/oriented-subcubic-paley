import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs002N
import Draft.Core.GateRowsData.Hubs140F
import Draft.Core.GateRowsData.Hubs511F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F808

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs140F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F808
