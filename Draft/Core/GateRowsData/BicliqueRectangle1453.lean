module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs415FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1453

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs003F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x63ce5551d4e83b, 0x6a11e71ab95a74, 0x6ab198c3987401, 0x6ab2d8f3855474,
   0x6aae1561d0b41f, 0x6a31a731c00c04, 0x664e05c2b0e814, 0xd5230e13e0e81a0b,
   0x634f1571d07413]

def area0 : Nat := 0x5bf162c78b5e2c58b1e3c58f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1453

namespace Seven.GateStar.Bank

theorem r012003415 : AllLabels ⟨0,1,2⟩ ⟨0,0,3⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs003F.fits Hubs415F.fits Hubs012N.sound Hubs003F.sound Hubs415F.sound false 2 Joint.F1453.selected Joint.F1453.complete

end Seven.GateStar.Bank
