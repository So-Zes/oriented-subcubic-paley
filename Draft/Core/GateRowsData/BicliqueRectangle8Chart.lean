module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001N
public import Draft.Core.GateRowsData.Hubs014F
public import Draft.Core.GateRowsData.Hubs152F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F8

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs014F.chart Hubs152F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F8
