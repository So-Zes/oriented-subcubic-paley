module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs201FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F947

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs053F.chart Hubs201F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcda2a9b, 0x19c988a203, 0x16e1c4c23c, 0x1a726c6a1b,
   0x162228a201, 0x18aa8c5e03, 0x1a6bf54603, 0x16a2806201,
   0x1a33193605, 0x16d988a237, 0x18aa8c6803, 0x19b3f46a03]

def area0 : Nat := 0x3fff6bffffffffffeeffefcff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a726cba10, 0x16e2186201, 0x1a726cfa06, 0x16fa286a31,
   0x16e18cc460]

def area1 : Nat := 0x4809d03580135911700deb80

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| area1) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join checked1)

end Seven.GateStar.Joint.F947

namespace Seven.GateStar.Bank

theorem r004053201 : AllLabels ⟨0,0,4⟩ ⟨0,5,3⟩ ⟨2,0,1⟩ :=
  Masks.labels Hubs004N.fits Hubs053F.fits Hubs201F.fits Hubs004N.sound Hubs053F.sound Hubs201F.sound Joint.F947.complete.read

end Seven.GateStar.Bank
