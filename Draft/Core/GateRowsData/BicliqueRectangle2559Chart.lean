module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034N
public import Draft.Core.GateRowsData.Hubs451F
public import Draft.Core.GateRowsData.Hubs534F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2559

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs534F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨2,686,9604⟩ table

end Seven.GateStar.Joint.F2559
