module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001N
public import Draft.Core.GateRowsData.Hubs114F
public import Draft.Core.GateRowsData.Hubs142F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F241

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs114F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,2744,9604⟩ table

end Seven.GateStar.Joint.F241
