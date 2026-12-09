module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034N
public import Draft.Core.GateRowsData.Hubs444F
public import Draft.Core.GateRowsData.Hubs541F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2500

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs444F.chart Hubs541F.chart
abbrev Covered := Masks.Cover ⟨2,2744,9604⟩ table

end Seven.GateStar.Joint.F2500
