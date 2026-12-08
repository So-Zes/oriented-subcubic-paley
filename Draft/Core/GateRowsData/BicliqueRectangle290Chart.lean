import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs131F
import Draft.Core.GateRowsData.Hubs422F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F290

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs422F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F290
