module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs044N
public import Draft.Core.GateRowsData.Hubs434F
public import Draft.Core.GateRowsData.Hubs451F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2747

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs434F.chart Hubs451F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F2747
