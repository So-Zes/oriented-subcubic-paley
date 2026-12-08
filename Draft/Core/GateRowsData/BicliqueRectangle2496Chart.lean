import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs034N
import Draft.Core.GateRowsData.Hubs443F
import Draft.Core.GateRowsData.Hubs542F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2496

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs542F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F2496
