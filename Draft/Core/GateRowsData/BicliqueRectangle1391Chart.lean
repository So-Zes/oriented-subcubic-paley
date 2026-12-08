import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs401F
import Draft.Core.GateRowsData.Hubs440F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1391

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs401F.chart Hubs440F.chart
abbrev Covered := Masks.Cover ⟨28,196,196⟩ table

end Seven.GateStar.Joint.F1391
