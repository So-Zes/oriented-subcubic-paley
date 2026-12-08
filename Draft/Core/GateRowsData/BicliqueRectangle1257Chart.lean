import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs114F
import Draft.Core.GateRowsData.Hubs141F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1257

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs114F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨28,2744,2744⟩ table

end Seven.GateStar.Joint.F1257
