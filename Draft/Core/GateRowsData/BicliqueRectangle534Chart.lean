module

public import Draft.Core.GateMaskRectangles
public import Draft.Core.GateRowsData.Hubs001N
public import Draft.Core.GateRowsData.Hubs142F
public import Draft.Core.GateRowsData.Hubs440F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F534

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs440F.chart Hubs142F.chart
abbrev Covered := Masks.Claim ⟨2,196,9604⟩ table

end Seven.GateStar.Joint.F534
