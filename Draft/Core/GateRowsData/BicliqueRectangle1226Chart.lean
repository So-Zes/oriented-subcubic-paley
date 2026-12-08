import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs104F
import Draft.Core.GateRowsData.Hubs412F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1226

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs104F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F1226
