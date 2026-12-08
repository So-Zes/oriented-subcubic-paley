import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs012N
import Draft.Core.GateRowsData.Hubs301F
import Draft.Core.GateRowsData.Hubs450F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1607

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs301F.chart Hubs450F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

end Seven.GateStar.Joint.F1607
