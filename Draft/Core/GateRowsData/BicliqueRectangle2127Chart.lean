module

public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs022N
public import Draft.Core.GateRowsData.Hubs203F
public import Draft.Core.GateRowsData.Hubs322F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2127

def table : Masks.Tables := Masks.Tables.stored Hubs022N.chart Hubs203F.chart Hubs322F.chart
abbrev Covered := Masks.Cover ⟨343,49,2401⟩ table

end Seven.GateStar.Joint.F2127
