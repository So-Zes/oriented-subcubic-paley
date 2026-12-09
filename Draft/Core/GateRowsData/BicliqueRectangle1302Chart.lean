module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs213F
public import Draft.Core.GateRowsData.Hubs411F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1302

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs213F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨28,686,2744⟩ table

end Seven.GateStar.Joint.F1302
