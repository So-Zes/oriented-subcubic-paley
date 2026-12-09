module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs044N
public import Draft.Core.GateRowsData.Hubs444F
public import Draft.Core.GateRowsData.Hubs504F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2752

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs504F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨28,686,2744⟩ table

end Seven.GateStar.Joint.F2752
