module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs011N
public import Draft.Core.GateRowsData.Hubs301F
public import Draft.Core.GateRowsData.Hubs442F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1330

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs301F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

end Seven.GateStar.Joint.F1330
