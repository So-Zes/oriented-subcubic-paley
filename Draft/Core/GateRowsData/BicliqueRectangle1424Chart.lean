import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs404F
import Draft.Core.GateRowsData.Hubs510F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1424

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs404F.chart Hubs510F.chart
abbrev Covered := Masks.Cover ⟨28,196,686⟩ table

end Seven.GateStar.Joint.F1424
