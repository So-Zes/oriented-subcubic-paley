import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs012N
import Draft.Core.GateRowsData.Hubs113F
import Draft.Core.GateRowsData.Hubs231F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1536

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs113F.chart Hubs231F.chart
abbrev Covered := Masks.Cover ⟨98,196,686⟩ table

end Seven.GateStar.Joint.F1536
