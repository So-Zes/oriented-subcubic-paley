module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs401F
public import Draft.Core.GateRowsData.Hubs423F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1390

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs401F.chart Hubs423F.chart
abbrev Covered := Masks.Cover ⟨28,196,686⟩ table

end Seven.GateStar.Joint.F1390
