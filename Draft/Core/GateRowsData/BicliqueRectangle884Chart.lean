import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs002N
import Draft.Core.GateRowsData.Hubs240F
import Draft.Core.GateRowsData.Hubs440F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F884

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs440F.chart Hubs240F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

end Seven.GateStar.Joint.F884
