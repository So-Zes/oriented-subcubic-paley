module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs012N
public import Draft.Core.GateRowsData.Hubs301F
public import Draft.Core.GateRowsData.Hubs450F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1607

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs301F.chart Hubs450F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

end Seven.GateStar.Joint.F1607
