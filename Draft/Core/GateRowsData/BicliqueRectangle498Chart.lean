import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs240F
import Draft.Core.GateRowsData.Hubs421F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F498

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs240F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨2,686,9604⟩ table

end Seven.GateStar.Joint.F498
