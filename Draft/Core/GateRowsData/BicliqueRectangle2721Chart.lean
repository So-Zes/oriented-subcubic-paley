import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs044N
import Draft.Core.GateRowsData.Hubs404F
import Draft.Core.GateRowsData.Hubs445F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2721

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs404F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F2721
