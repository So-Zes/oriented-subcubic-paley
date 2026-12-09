module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs141F
public import Draft.Core.GateRowsData.Hubs213F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1300

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs213F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨28,686,2744⟩ table

end Seven.GateStar.Joint.F1300
