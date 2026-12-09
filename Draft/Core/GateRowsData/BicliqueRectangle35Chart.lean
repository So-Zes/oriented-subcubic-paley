module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001N
public import Draft.Core.GateRowsData.Hubs015F
public import Draft.Core.GateRowsData.Hubs241F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F35

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs015F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,686,9604⟩ table

end Seven.GateStar.Joint.F35
