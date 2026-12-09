module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs014N
public import Draft.Core.GateRowsData.Hubs210F
public import Draft.Core.GateRowsData.Hubs404F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2034

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs404F.chart Hubs210F.chart
abbrev Covered := Masks.Cover ⟨28,196,686⟩ table

end Seven.GateStar.Joint.F2034
