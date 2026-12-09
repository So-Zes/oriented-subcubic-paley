module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs144NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3192

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs333F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨392,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab11572a51061, 0x68d267eb511461, 0x6950c71a68ea3c, 0x6691c6e2a8c461,
   0x66d0d59a6d1461, 0x5fae05da4d1060, 0x6aaf54d220d44f, 0x6951564aa8b241,
   0x6691b5524d043e, 0x68b05701c07c27, 0xd523311549d4a238, 0x69508712b92449]

def area0 : Nat := 0x810c000000bf3da9b51adcffc2c3d7fd5b9effd145abaffff84780004436e7f29a1fffbbfceeb77fc63efdef4bebdfff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc65cce269a8cd03c, 0x5ead3549804e1c, 0x68ac33a9649216, 0x694e24d1842008,
   0x6ab0c762c9243c, 0x6ab2e8cacc9e06, 0x64d1560a287c16, 0x604e04d220c010,
   0x66d15571d46227, 0x6691c7a38d5c41, 0x65d1b609c04006, 0x6a51b82a993468]

def area1 : Nat := 0x106400000014e31b67f7f35a46d379a4711d7ed4757d756db431800025999e4063016047990044791046063115667991cc

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a91187b4d2688]

def area2 : Nat := 0x2000000000000000000022420000240800a21801020028038002

theorem checked2 : Covered area2 :=
  Masks.Cover.product (Masks.Product.column 392) hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F3192

namespace Seven.GateStar.Bank

theorem r144333214 : AllLabels ⟨1,4,4⟩ ⟨3,3,3⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs333F.fits Hubs214F.fits Hubs144N.sound Hubs333F.sound Hubs214F.sound false 1 Joint.F3192.selected Joint.F3192.complete

end Seven.GateStar.Bank
