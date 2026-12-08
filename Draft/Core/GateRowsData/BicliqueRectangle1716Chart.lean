import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs013N
import Draft.Core.GateRowsData.Hubs122F
import Draft.Core.GateRowsData.Hubs131F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1716

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs131F.chart Hubs122F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F1716
