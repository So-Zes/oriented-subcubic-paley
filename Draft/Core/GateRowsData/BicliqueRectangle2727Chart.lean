import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs044N
import Draft.Core.GateRowsData.Hubs414F
import Draft.Core.GateRowsData.Hubs444F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2727

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs414F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨28,2744,2744⟩ table

end Seven.GateStar.Joint.F2727
