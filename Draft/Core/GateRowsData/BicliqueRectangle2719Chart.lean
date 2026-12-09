module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs044N
public import Draft.Core.GateRowsData.Hubs344F
public import Draft.Core.GateRowsData.Hubs514F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2719

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs344F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F2719
