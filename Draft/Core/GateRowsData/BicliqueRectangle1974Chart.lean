import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs014N
import Draft.Core.GateRowsData.Hubs120F
import Draft.Core.GateRowsData.Hubs134F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1974

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs134F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨28,196,686⟩ table

end Seven.GateStar.Joint.F1974
