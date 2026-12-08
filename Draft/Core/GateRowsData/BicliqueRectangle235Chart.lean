import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs113F
import Draft.Core.GateRowsData.Hubs242F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F235

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs113F.chart Hubs242F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F235
