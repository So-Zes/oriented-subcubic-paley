import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs012N
import Draft.Core.GateRowsData.Hubs141F
import Draft.Core.GateRowsData.Hubs410F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1640

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs410F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨98,196,2744⟩ table

end Seven.GateStar.Joint.F1640
