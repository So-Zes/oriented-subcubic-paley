import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs044N
import Draft.Core.GateRowsData.Hubs344F
import Draft.Core.GateRowsData.Hubs514F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2719

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs344F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F2719
