import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs113F
import Draft.Core.GateRowsData.Hubs142F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1238

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs113F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F1238
