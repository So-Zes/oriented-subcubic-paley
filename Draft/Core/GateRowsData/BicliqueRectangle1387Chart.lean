import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs240F
import Draft.Core.GateRowsData.Hubs401F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1387

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs401F.chart Hubs240F.chart
abbrev Covered := Masks.Cover ⟨28,196,686⟩ table

end Seven.GateStar.Joint.F1387
