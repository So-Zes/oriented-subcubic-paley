module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002N
public import Draft.Core.GateRowsData.Hubs250F
public import Draft.Core.GateRowsData.Hubs520F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F859

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs250F.chart Hubs520F.chart
abbrev Covered := Masks.Cover ⟨7,2401,2401⟩ table

end Seven.GateStar.Joint.F859
