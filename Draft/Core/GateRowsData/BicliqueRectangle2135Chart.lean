import Draft.Core.GateRowsData.BicliqueStripWidths
import Draft.Core.GateRowsData.Hubs022N
import Draft.Core.GateRowsData.Hubs223F
import Draft.Core.GateRowsData.Hubs302F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2135

def table : Masks.Tables := Masks.Tables.stored Hubs022N.chart Hubs302F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨343,49,2401⟩ table

end Seven.GateStar.Joint.F2135
