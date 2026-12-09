module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs021FSound
public import Draft.Core.GateRowsData.Hubs133FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1080

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs133F.chart Hubs021F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb90e439, 0x11580d9e72, 0xb915639, 0x10c0150039,
   0x102880f239, 0x10b80d9e72, 0x1120150039, 0x101821e472]

def area0 : Nat := 0x3ffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : area0 = mask 98 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F1080

namespace Seven.GateStar.Bank

theorem r005133021 : AllLabels ⟨0,0,5⟩ ⟨1,3,3⟩ ⟨0,2,1⟩ :=
  Masks.labels Hubs005N.fits Hubs133F.fits Hubs021F.fits Hubs005N.sound Hubs133F.sound Hubs021F.sound Joint.F1080.complete.read

end Seven.GateStar.Bank
