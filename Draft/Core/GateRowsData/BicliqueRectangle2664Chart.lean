import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs035N
import Draft.Core.GateRowsData.Hubs442F
import Draft.Core.GateRowsData.Hubs443F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2664

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs443F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F2664
