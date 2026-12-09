module

public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs125F
public import Draft.Core.GateRowsData.Hubs301F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1309

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs301F.chart Hubs125F.chart
abbrev Covered := Masks.Cover ⟨28,14,33614⟩ table

end Seven.GateStar.Joint.F1309
