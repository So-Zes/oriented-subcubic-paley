import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs035N
import Draft.Core.GateRowsData.Hubs440F
import Draft.Core.GateRowsData.Hubs445F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2656

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs440F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F2656
