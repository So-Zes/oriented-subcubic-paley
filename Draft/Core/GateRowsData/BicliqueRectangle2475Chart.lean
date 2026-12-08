import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs034N
import Draft.Core.GateRowsData.Hubs142F
import Draft.Core.GateRowsData.Hubs443F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2475

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

end Seven.GateStar.Joint.F2475
