module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002N
public import Draft.Core.GateRowsData.Hubs014F
public import Draft.Core.GateRowsData.Hubs241F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F584

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs014F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F584
