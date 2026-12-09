module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034N
public import Draft.Core.GateRowsData.Hubs431F
public import Draft.Core.GateRowsData.Hubs545F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2435

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs431F.chart Hubs545F.chart
abbrev Covered := Masks.Cover ⟨2,196,33614⟩ table

end Seven.GateStar.Joint.F2435
