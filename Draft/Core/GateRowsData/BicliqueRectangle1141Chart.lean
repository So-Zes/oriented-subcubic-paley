import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs023F
import Draft.Core.GateRowsData.Hubs234F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1141

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs023F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

end Seven.GateStar.Joint.F1141
