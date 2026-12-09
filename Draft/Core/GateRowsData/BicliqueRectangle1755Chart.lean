module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013N
public import Draft.Core.GateRowsData.Hubs121F
public import Draft.Core.GateRowsData.Hubs141F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1755

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs141F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,2744,9604⟩ table

end Seven.GateStar.Joint.F1755
