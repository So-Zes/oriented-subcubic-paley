module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035N
public import Draft.Core.GateRowsData.Hubs440F
public import Draft.Core.GateRowsData.Hubs445F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2656

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs440F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F2656
