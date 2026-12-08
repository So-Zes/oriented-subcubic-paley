import Draft.Core.GateRowsData.BicliqueWidths
import Draft.Core.GateRowsData.Hubs012N
import Draft.Core.GateRowsData.Hubs123F
import Draft.Core.GateRowsData.Hubs401F

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1633

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs401F.chart Hubs123F.chart
abbrev Covered := Masks.Cover ⟨98,196,686⟩ table

end Seven.GateStar.Joint.F1633
