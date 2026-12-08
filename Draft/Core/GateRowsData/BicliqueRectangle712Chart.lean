import Draft.Core.GateMaskBlocks
import Draft.Core.GateRowsData.Hubs002N
import Draft.Core.GateRowsData.Hubs113F
import Draft.Core.GateRowsData.Hubs151F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F712

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs113F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F712
