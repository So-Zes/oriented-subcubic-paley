module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs454FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2788

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs303F.chart Hubs454F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x675016d3009c13, 0x690cf601142a07, 0x611016b190a02a, 0x6912c68990b823,
   0x675166e9ac5c24, 0x69901601f89c15, 0x34f87a91001c, 0x3016ea1c802a,
   0x691016eb2d6c5c, 0x33a641e48e2a, 0x606d64e9e0c82a, 0x620c84e9e4aa1d]

def area0 : Nat := 0x2dcb3eaddff5e2d58f56bc5eb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2788

namespace Seven.GateStar.Bank

theorem r045303454 : AllLabels ⟨0,4,5⟩ ⟨3,0,3⟩ ⟨4,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs303F.fits Hubs454F.fits Hubs045N.sound Hubs303F.sound Hubs454F.sound false 2 Joint.F2788.selected Joint.F2788.complete

end Seven.GateStar.Bank
