module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs012N
public import Draft.Core.GateRowsData.Hubs141F
public import Draft.Core.GateRowsData.Hubs410F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1640

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs410F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨98,196,2744⟩ table

end Seven.GateStar.Joint.F1640
