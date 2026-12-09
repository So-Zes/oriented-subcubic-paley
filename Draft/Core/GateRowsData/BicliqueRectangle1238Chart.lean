module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs113F
public import Draft.Core.GateRowsData.Hubs142F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1238

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs113F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F1238
