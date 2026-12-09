module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034N
public import Draft.Core.GateRowsData.Hubs443F
public import Draft.Core.GateRowsData.Hubs542F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2496

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs542F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F2496
