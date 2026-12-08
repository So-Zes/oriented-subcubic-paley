import Draft.Core.GateFastProducts
import Draft.Core.GateRowsData.Hubs055N
import Draft.Core.GateRowsData.Hubs333F
import Draft.Core.GateRowsData.Hubs525F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2855

def table : Masks.Tables := Masks.Tables.stored Hubs055N.chart Hubs333F.chart Hubs525F.chart
abbrev Covered := Masks.Cover ⟨343,1,117649⟩ table

end Seven.GateStar.Joint.F2855
