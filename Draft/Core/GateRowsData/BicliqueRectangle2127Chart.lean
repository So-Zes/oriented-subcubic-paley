import Draft.Core.GateRowsData.BicliqueStripWidths
import Draft.Core.GateRowsData.Hubs022N
import Draft.Core.GateRowsData.Hubs203F
import Draft.Core.GateRowsData.Hubs322F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2127

def table : Masks.Tables := Masks.Tables.stored Hubs022N.chart Hubs203F.chart Hubs322F.chart
abbrev Covered := Masks.Cover ⟨343,49,2401⟩ table

end Seven.GateStar.Joint.F2127
