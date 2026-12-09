module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs243FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1090

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs343F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab1e82001, 0x18ebd04005, 0xcba0a51, 0x18eb909008,
   0x1599a88002, 0x1ab4748203, 0x1972ac7210, 0xb913659,
   0x1599641001, 0x186ae42001]

def area0 : Nat := 0x3ffffffffffffffffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : area0 = mask 98 := by decide +kernel
  exact covers ▸ checked0

end Seven.GateStar.Joint.F1090

namespace Seven.GateStar.Bank

theorem r005343243 : AllLabels ⟨0,0,5⟩ ⟨3,4,3⟩ ⟨2,4,3⟩ :=
  Masks.labels Hubs005N.fits Hubs343F.fits Hubs243F.fits Hubs005N.sound Hubs343F.sound Hubs243F.sound Joint.F1090.complete.read

end Seven.GateStar.Bank
