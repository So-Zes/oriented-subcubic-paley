import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs035N
import Draft.Core.GateRowsData.Hubs533F
import Draft.Core.GateRowsData.Hubs552F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2687

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs533F.chart Hubs552F.chart
abbrev Covered := Masks.Cover ⟨7,49,117649⟩ table

end Seven.GateStar.Joint.F2687
