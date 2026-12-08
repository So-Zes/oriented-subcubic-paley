import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs002N
import Draft.Core.GateRowsData.Hubs232F
import Draft.Core.GateRowsData.Hubs520F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F854

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs232F.chart Hubs520F.chart
abbrev Covered := Masks.Cover ⟨7,2401,2401⟩ table

end Seven.GateStar.Joint.F854
