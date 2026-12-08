import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs002N
import Draft.Core.GateRowsData.Hubs240F
import Draft.Core.GateRowsData.Hubs411F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F856

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs240F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨7,686,2744⟩ table

end Seven.GateStar.Joint.F856
