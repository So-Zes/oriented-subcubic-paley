module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs503FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1914

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs503F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨2,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a9380e23e, 0x1aac6d5c3c, 0x18e388ea16, 0x171aa4e03c,
   0x1aac715c70]

def area0 : Nat := 0x3ffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : area0 = mask 98 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F1914

namespace Seven.GateStar.Bank

theorem r013503111 : AllLabels ⟨0,1,3⟩ ⟨5,0,3⟩ ⟨1,1,1⟩ :=
  Masks.labels Hubs013N.fits Hubs503F.fits Hubs111F.fits Hubs013N.sound Hubs503F.sound Hubs111F.sound Joint.F1914.complete.read

end Seven.GateStar.Bank
