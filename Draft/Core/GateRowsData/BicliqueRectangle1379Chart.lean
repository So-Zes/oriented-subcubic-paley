module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs115F
public import Draft.Core.GateRowsData.Hubs401F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1379

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs401F.chart Hubs115F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F1379
