module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035N
public import Draft.Core.GateRowsData.Hubs353F
public import Draft.Core.GateRowsData.Hubs552F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2619

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs353F.chart Hubs552F.chart
abbrev Covered := Masks.Cover ⟨7,49,117649⟩ table

end Seven.GateStar.Joint.F2619
