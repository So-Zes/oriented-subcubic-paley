import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs034N
import Draft.Core.GateRowsData.Hubs344F
import Draft.Core.GateRowsData.Hubs551F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2380

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs344F.chart Hubs551F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F2380
