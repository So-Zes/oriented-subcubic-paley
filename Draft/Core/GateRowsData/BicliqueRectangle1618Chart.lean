module

public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs012N
public import Draft.Core.GateRowsData.Hubs151F
public import Draft.Core.GateRowsData.Hubs310F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1618

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs310F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨98,14,9604⟩ table

end Seven.GateStar.Joint.F1618
