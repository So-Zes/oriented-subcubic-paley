module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs044N
public import Draft.Core.GateRowsData.Hubs404F
public import Draft.Core.GateRowsData.Hubs553F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2723

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs404F.chart Hubs553F.chart
abbrev Covered := Masks.Cover ⟨28,196,2401⟩ table

end Seven.GateStar.Joint.F2723
