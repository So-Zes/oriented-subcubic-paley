module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002N
public import Draft.Core.GateRowsData.Hubs240F
public import Draft.Core.GateRowsData.Hubs440F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F884

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs440F.chart Hubs240F.chart
abbrev Covered := Masks.Cover ⟨7,196,686⟩ table

end Seven.GateStar.Joint.F884
