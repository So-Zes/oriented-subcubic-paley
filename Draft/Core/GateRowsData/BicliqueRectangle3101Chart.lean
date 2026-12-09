module

public import Draft.Core.GateRowsData.BicliqueWidths
public import Draft.Core.GateRowsData.Hubs134N
public import Draft.Core.GateRowsData.Hubs431F
public import Draft.Core.GateRowsData.Hubs454F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3101

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs431F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨28,196,9604⟩ table

end Seven.GateStar.Joint.F3101
