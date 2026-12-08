import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs014N
import Draft.Core.GateRowsData.Hubs210F
import Draft.Core.GateRowsData.Hubs404F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2034

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs404F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨28,196,686⟩ table

end Seven.GateStar.Joint.F2034
