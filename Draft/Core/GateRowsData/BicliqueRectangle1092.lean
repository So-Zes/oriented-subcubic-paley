module

public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs343FSound
public import Draft.Core.GateRowsData.Hubs504FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1092

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs343F.chart Hubs504F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17d1546817, 0x17d36d3c1d, 0x1963c8e224, 0x14b1e4742e,
   0x167b087203, 0x1861007a2e, 0x1712186c0b, 0x1a54313c3b,
   0x183b4cca4f, 0x19aa787c1f, 0x169ae4ba03, 0x19ab28ba05]

def area0 : Nat := 0x3f7ffdffefffdffaebacb377e

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1812991209, 0x19ab3c7a17, 0x160a006424, 0x189b7d3c2c,
   0x1883a09e02, 0x1a0a249e05, 0x186308da05, 0x1a2c08ba0a,
   0x1a2b687a0d, 0x1a61d88017, 0x14f2006e24, 0x1899cc802e]

def area1 : Nat := 0xac206325330609fdcffdc090

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1512006c30, 0x1551b47436]

def area2 : Nat := 0x2800a00280000040000002801

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

theorem complete : Covered (mask 98) := by
  have covers : (area0 ||| (area1 ||| area2)) = mask 98 := by decide +kernel
  exact covers ▸ (checked0.join (checked1.join checked2))

end Seven.GateStar.Joint.F1092

namespace Seven.GateStar.Bank

theorem r005343504 : AllLabels ⟨0,0,5⟩ ⟨3,4,3⟩ ⟨5,0,4⟩ :=
  Masks.labels Hubs005N.fits Hubs343F.fits Hubs504F.fits Hubs005N.sound Hubs343F.sound Hubs504F.sound Joint.F1092.complete.read

end Seven.GateStar.Bank
