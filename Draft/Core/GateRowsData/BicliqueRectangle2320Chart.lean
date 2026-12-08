import Draft.Core.GateFastProducts
import Draft.Core.GateRowsData.Hubs000F
import Draft.Core.GateRowsData.Hubs025N
import Draft.Core.GateRowsData.Hubs252F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2320

def table : Masks.Tables := Masks.Tables.stored Hubs025N.chart Hubs000F.chart Hubs252F.chart
abbrev Covered := Masks.Cover ⟨343,1,117649⟩ table

end Seven.GateStar.Joint.F2320
