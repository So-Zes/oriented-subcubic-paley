import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs011N
import Draft.Core.GateRowsData.Hubs301F
import Draft.Core.GateRowsData.Hubs442F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1330

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs301F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

end Seven.GateStar.Joint.F1330
