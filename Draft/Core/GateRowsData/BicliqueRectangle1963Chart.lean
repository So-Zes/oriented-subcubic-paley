import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs014N
import Draft.Core.GateRowsData.Hubs121F
import Draft.Core.GateRowsData.Hubs131F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1963

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs131F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F1963
