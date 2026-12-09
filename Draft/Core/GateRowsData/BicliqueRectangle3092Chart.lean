module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs134N
public import Draft.Core.GateRowsData.Hubs344F
public import Draft.Core.GateRowsData.Hubs550F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3092

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs344F.chart Hubs550F.chart
abbrev Covered := Masks.Cover ⟨28,196,2401⟩ table

end Seven.GateStar.Joint.F3092
