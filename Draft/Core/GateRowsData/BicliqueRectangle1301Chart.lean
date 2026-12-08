import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs213F
import Draft.Core.GateRowsData.Hubs402F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1301

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs213F.chart Hubs402F.chart
abbrev Covered := Masks.Cover ⟨28,686,686⟩ table

end Seven.GateStar.Joint.F1301
