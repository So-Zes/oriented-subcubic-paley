import Draft.Core.GateRowsData.BicliqueStripWidths
import Draft.Core.GateRowsData.Hubs012N
import Draft.Core.GateRowsData.Hubs151F
import Draft.Core.GateRowsData.Hubs310F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1618

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs310F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨98,14,9604⟩ table

end Seven.GateStar.Joint.F1618
