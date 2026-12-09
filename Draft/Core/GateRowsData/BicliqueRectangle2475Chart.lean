module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034N
public import Draft.Core.GateRowsData.Hubs142F
public import Draft.Core.GateRowsData.Hubs443F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2475

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs142F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

end Seven.GateStar.Joint.F2475
