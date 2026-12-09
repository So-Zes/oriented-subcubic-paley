module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs012N
public import Draft.Core.GateRowsData.Hubs103F
public import Draft.Core.GateRowsData.Hubs234F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1521

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs103F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨98,14,686⟩ table

end Seven.GateStar.Joint.F1521
