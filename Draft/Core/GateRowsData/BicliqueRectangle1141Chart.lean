module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs023F
public import Draft.Core.GateRowsData.Hubs234F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1141

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs023F.chart Hubs234F.chart
abbrev Covered := Masks.Cover ⟨28,49,686⟩ table

end Seven.GateStar.Joint.F1141
