import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs134N
import Draft.Core.GateRowsData.Hubs442F
import Draft.Core.GateRowsData.Hubs443F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3119

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs443F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F3119
