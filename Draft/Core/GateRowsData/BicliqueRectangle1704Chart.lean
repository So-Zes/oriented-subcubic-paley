module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013N
public import Draft.Core.GateRowsData.Hubs111F
public import Draft.Core.GateRowsData.Hubs151F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1704

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs111F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,2744,9604⟩ table

end Seven.GateStar.Joint.F1704
