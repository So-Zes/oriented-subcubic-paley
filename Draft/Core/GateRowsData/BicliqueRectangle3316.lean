module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs003FSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs345NSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3316

def table : Masks.Tables := Masks.Tables.stored Hubs345N.chart Hubs003F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x344719c4781b, 0x6732d8e381521a, 0x31b551d47014, 0x6a51c57a80e029,
   0x34d63aa47005, 0x3558cb887c0a, 0x31b73aa8ea3c, 0x3288e3815c05]

def area0 : Nat := 0x2fbbfead5fb77bf7db7fbffbf

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨3,4,5⟩ ⟨0,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨3,4,5⟩ ⟨0,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3316

namespace Seven.GateStar.Bank

theorem r345003144 : AllLabels ⟨3,4,5⟩ ⟨0,0,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs345N.fits Hubs003F.fits Hubs144F.fits Hubs345N.sound Hubs003F.sound Hubs144F.sound false 2 Joint.F3316.selected Joint.F3316.complete

end Seven.GateStar.Bank
