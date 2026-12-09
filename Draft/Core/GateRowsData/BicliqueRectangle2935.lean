module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs123NSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2935

def table : Masks.Tables := Masks.Tables.stored Hubs123N.chart Hubs000F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69f0860190b832, 0x6992480b59782a, 0xd062ce9602a0e251, 0x654ca52138461c,
   0x3166b300f255, 0xd05ecbc3a938541c, 0x5f4d6602910e2a, 0x690eb5221cd65c,
   0x658ce401707023, 0x68cec601ac8a15, 0x69efd6b20c922a, 0x61ece51a489c23]

def area0 : Nat := 0x58b162c58b162cd8b366c581

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6751674b00de62, 0xd3e591662300e262]

def area1 : Nat := 0x40000000000000002140000a

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,2,3⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨1,2,3⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2935

namespace Seven.GateStar.Bank

theorem r123000424 : AllLabels ⟨1,2,3⟩ ⟨0,0,0⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs123N.fits Hubs000F.fits Hubs424F.fits Hubs123N.sound Hubs000F.sound Hubs424F.sound false 1 Joint.F2935.selected Joint.F2935.complete

end Seven.GateStar.Bank
