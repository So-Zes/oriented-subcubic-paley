module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001N
public import Draft.Core.GateRowsData.Hubs240F
public import Draft.Core.GateRowsData.Hubs421F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F498

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs240F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨2,686,9604⟩ table

end Seven.GateStar.Joint.F498
