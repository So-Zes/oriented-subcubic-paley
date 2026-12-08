import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs013N
import Draft.Core.GateRowsData.Hubs131F
import Draft.Core.GateRowsData.Hubs221F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1723

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs131F.chart Hubs221F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F1723
