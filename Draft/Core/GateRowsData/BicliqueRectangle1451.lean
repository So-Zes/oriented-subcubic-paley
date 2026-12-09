module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1451

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs003F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab518caa8ec3c, 0x6a4e671ab87004, 0x6a506702d55a46, 0x6aae74a1c42804,
   0x6a31e712b4e838, 0x6a9538f38d5405, 0x6a7328e2d51838, 0xbe5e6e83e9201402,
   0x6a919712b8760a, 0x6a91b72aa8e221, 0x5f2ae460f01402, 0x6511b70ab4ec3a]

def area0 : Nat := 0x37ab5f2ddab5ffd5cbb635789

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68b1c79918280b, 0x622f15c2b07813]

def area1 : Nat := 0x1000008000008508102

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1451

namespace Seven.GateStar.Bank

theorem r012003412 : AllLabels ⟨0,1,2⟩ ⟨0,0,3⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs003F.fits Hubs412F.fits Hubs012N.sound Hubs003F.sound Hubs412F.sound false 2 Joint.F1451.selected Joint.F1451.complete

end Seven.GateStar.Bank
