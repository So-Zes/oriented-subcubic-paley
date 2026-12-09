module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002N
public import Draft.Core.GateRowsData.Hubs041F
public import Draft.Core.GateRowsData.Hubs214F

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F650

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs041F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨7,196,9604⟩ table

end Seven.GateStar.Joint.F650
