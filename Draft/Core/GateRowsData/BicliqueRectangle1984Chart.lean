import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs014N
import Draft.Core.GateRowsData.Hubs111F
import Draft.Core.GateRowsData.Hubs231F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1984

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs231F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨28,686,2744⟩ table

end Seven.GateStar.Joint.F1984
