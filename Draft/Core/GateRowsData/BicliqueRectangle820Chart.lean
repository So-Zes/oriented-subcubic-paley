import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs002N
import Draft.Core.GateRowsData.Hubs223F
import Draft.Core.GateRowsData.Hubs232F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F820

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs223F.chart Hubs232F.chart
abbrev Covered := Masks.Cover ⟨7,2401,2401⟩ table

end Seven.GateStar.Joint.F820
