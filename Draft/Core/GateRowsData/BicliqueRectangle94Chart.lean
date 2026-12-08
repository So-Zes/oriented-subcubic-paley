import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs041F
import Draft.Core.GateRowsData.Hubs215F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F94

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs041F.chart Hubs215F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F94
