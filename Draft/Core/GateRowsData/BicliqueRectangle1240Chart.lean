import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs113F
import Draft.Core.GateRowsData.Hubs151F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1240

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs113F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F1240
