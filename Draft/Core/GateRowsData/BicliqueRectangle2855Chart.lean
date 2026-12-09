module

public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs055N
public import Draft.Core.GateRowsData.Hubs333F
public import Draft.Core.GateRowsData.Hubs525F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2855

def table : Masks.Tables := Masks.Tables.stored Hubs055N.chart Hubs333F.chart Hubs525F.chart
abbrev Covered := Masks.Cover ⟨343,1,117649⟩ table

end Seven.GateStar.Joint.F2855
