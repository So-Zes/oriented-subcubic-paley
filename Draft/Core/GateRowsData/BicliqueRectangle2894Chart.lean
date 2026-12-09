module

public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000F
public import Draft.Core.GateRowsData.Hubs114N
public import Draft.Core.GateRowsData.Hubs152F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2894

def table : Masks.Tables := Masks.Tables.stored Hubs114N.chart Hubs000F.chart Hubs152F.chart
abbrev Covered := Masks.Cover ⟨392,1,33614⟩ table

end Seven.GateStar.Joint.F2894
