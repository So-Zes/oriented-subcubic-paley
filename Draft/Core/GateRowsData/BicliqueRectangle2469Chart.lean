import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs034N
import Draft.Core.GateRowsData.Hubs441F
import Draft.Core.GateRowsData.Hubs454F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2469

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs441F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨2,2744,9604⟩ table

end Seven.GateStar.Joint.F2469
