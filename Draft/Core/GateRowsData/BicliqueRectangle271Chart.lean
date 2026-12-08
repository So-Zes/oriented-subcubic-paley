import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs125F
import Draft.Core.GateRowsData.Hubs131F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F271

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs125F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F271
