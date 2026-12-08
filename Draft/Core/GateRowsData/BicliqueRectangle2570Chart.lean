import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs034N
import Draft.Core.GateRowsData.Hubs442F
import Draft.Core.GateRowsData.Hubs543F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2570

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs543F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨2,686,9604⟩ table

end Seven.GateStar.Joint.F2570
