module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2784

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs030F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨98,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x167b010040, 0x31f6b2e4f26b, 0x343a0c058053, 0x1964056487,
   0x34f8b12c8007, 0x17d3acb81c, 0x32c5c9e48e40, 0x32c84bac9a07,
   0x1792e4d632, 0x199c59ba0e, 0x30f4ea3d000e, 0x33a76b3d801c]

def area0 : Nat := 0x3defb7eedbf3e2d1cf76fdfcb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x32c5f9e4801d]

def area1 : Nat := 0x4080000008

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2784

namespace Seven.GateStar.Bank

theorem r045030444 : AllLabels ⟨0,4,5⟩ ⟨0,3,0⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs030F.fits Hubs444F.fits Hubs045N.sound Hubs030F.sound Hubs444F.sound false 2 Joint.F2784.selected Joint.F2784.complete

end Seven.GateStar.Bank
