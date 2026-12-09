module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs014N
public import Draft.Core.GateRowsData.Hubs120F
public import Draft.Core.GateRowsData.Hubs302F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1985

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs302F.chart Hubs120F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

end Seven.GateStar.Joint.F1985
