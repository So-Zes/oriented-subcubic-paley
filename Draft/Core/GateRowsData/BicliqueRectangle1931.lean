module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs514FSound
public import Draft.Core.GateRowsData.Hubs533FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1931

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs533F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5a2c2351943c0f, 0x6990d622994020, 0xcf20af4692285c1f, 0xd164afd5d0f4480d,
   0x5fad53d1645c0f, 0x6a8e261994620f, 0x65b1b54a28ba30, 0x69cdc59a310c5d,
   0x66d15689e09236, 0x68b19799bc7e3c, 0x6a9117ab08ca10, 0x5eaa7491408828]

def area0 : Nat := 0x251ab6084831f6044f340c18c

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5e8a33d14c481e, 0x64cff6bb449230, 0x5faa33d1809a24, 0x60ada61a28be46,
   0x6a5026ba042008, 0x68b2569a98c00b, 0x67d026fa98da1e, 0x668d14c2402c03,
   0x65311741105806, 0x5f69a409204e05, 0x68ae2653088c0f, 0x5faba381842e0a]

def area1 : Nat := 0x810125708019f1050121422

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x678e051a285c14, 0x68d216e0e04821, 0x66cdf57a24c038]

def area2 : Nat := 0x800204081

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1931

namespace Seven.GateStar.Bank

theorem r013533514 : AllLabels ⟨0,1,3⟩ ⟨5,3,3⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs533F.fits Hubs514F.fits Hubs013N.sound Hubs533F.sound Hubs514F.sound true 0 Joint.F1931.selected Joint.F1931.complete

end Seven.GateStar.Bank
