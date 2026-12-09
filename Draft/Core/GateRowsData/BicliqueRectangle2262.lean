module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2262

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x644ec519d0a208, 0xd01ecd76a3212420, 0x67cfc762088217, 0x30d76248a208,
   0x5666a308c44010, 0x684cc5da488224, 0x68cd4491886218, 0xcf9ead75da489c1c,
   0x69cf57a26c7a11, 0x65f25761c09420, 0x64d156e3517693, 0x69d4682bd48230]

def area0 : Nat := 0x51c4000f7fc000fff4fff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68d197ab314859, 0x60ee05da349208, 0x67ce9582487010, 0xbd5c4bb4911c4004]

def area1 : Nat := 0x20000000000880000108f048

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2262

namespace Seven.GateStar.Bank

theorem r024000244 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs244F.fits Hubs024N.sound Hubs000F.sound Hubs244F.sound false 1 Joint.F2262.selected Joint.F2262.complete

end Seven.GateStar.Bank
