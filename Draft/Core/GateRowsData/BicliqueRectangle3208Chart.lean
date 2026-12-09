module

public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs145N
public import Draft.Core.GateRowsData.Hubs333F
public import Draft.Core.GateRowsData.Hubs442F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3208

def table : Masks.Tables := Masks.Tables.stored Hubs145N.chart Hubs333F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨1372,1,9604⟩ table

end Seven.GateStar.Joint.F3208
