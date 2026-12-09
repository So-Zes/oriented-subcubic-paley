module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs012N
public import Draft.Core.GateRowsData.Hubs131F
public import Draft.Core.GateRowsData.Hubs213F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1562

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs131F.chart Hubs213F.chart
abbrev Covered := Masks.Cover ⟨98,196,686⟩ table

end Seven.GateStar.Joint.F1562
