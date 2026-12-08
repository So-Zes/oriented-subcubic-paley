import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs034N
import Draft.Core.GateRowsData.Hubs431F
import Draft.Core.GateRowsData.Hubs545F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2435

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs431F.chart Hubs545F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F2435
