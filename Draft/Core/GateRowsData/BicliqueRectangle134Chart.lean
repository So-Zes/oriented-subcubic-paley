import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs044F
import Draft.Core.GateRowsData.Hubs142F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F134

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs044F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

end Seven.GateStar.Joint.F134
