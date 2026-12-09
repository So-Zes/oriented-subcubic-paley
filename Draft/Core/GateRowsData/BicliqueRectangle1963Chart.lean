module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs014N
public import Draft.Core.GateRowsData.Hubs121F
public import Draft.Core.GateRowsData.Hubs131F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1963

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs131F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F1963
