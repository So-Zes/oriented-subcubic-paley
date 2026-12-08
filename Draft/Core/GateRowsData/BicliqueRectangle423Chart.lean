import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs150F
import Draft.Core.GateRowsData.Hubs511F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F423

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs150F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨2,686,9604⟩ table

end Seven.GateStar.Joint.F423
