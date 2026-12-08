import Draft.Core.GateMaskRectangles
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs142F
import Draft.Core.GateRowsData.Hubs440F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F534

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs142F.chart
abbrev Covered := Masks.Claim ⟨2,196,9604⟩ table

end Seven.GateStar.Joint.F534
