module

public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012N
public import Draft.Core.GateRowsData.Hubs124F
public import Draft.Core.GateRowsData.Hubs301F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1600

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs301F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨98,14,9604⟩ table

end Seven.GateStar.Joint.F1600
