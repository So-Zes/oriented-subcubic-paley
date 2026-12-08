import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs014N
import Draft.Core.GateRowsData.Hubs111F
import Draft.Core.GateRowsData.Hubs141F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1959

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs111F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨28,2744,2744⟩ table

end Seven.GateStar.Joint.F1959
