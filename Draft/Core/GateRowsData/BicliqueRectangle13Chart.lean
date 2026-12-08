import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs001N
import Draft.Core.GateRowsData.Hubs014F
import Draft.Core.GateRowsData.Hubs242F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F13

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs242F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F13
