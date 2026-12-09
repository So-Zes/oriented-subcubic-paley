module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001N
public import Draft.Core.GateRowsData.Hubs131F
public import Draft.Core.GateRowsData.Hubs442F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F293

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs442F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

end Seven.GateStar.Joint.F293
