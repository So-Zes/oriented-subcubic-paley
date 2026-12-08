import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs204F
import Draft.Core.GateRowsData.Hubs411F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1299

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs204F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨28,686,2744⟩ table

end Seven.GateStar.Joint.F1299
