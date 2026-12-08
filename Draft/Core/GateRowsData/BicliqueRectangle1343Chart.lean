import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs214F
import Draft.Core.GateRowsData.Hubs302F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1343

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs302F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨28,49,9604⟩ table

end Seven.GateStar.Joint.F1343
