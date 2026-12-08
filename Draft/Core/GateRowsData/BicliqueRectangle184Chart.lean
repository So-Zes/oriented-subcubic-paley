import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs051F
import Draft.Core.GateRowsData.Hubs214F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F184

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs051F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨2,686,9604⟩ table

end Seven.GateStar.Joint.F184
