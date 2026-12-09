module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs333FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2300

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs333F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2fa6b2c9002a, 0x69108601f0aa15, 0x682c85aa389c23, 0xd3a0cc8359384008,
   0x602cf52138460e, 0x34892290d615, 0x691016b2005407, 0x5bab5439704220,
   0x6aac8571a09c23, 0x5baa4401c8aa2a, 0xd4dacb93e0c82a00, 0x333521909c23]

def area0 : Nat := 0x3a6114a6229dff5244fffffed

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65924521ac9c14, 0x62d01679c8641c, 0x69106791005015, 0x602b5401545418]

def area1 : Nat := 0x204a908c000a1a80400020a5a

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨3,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2300

namespace Seven.GateStar.Bank

theorem r024333424 : AllLabels ⟨0,2,4⟩ ⟨3,3,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs333F.fits Hubs424F.fits Hubs024N.sound Hubs333F.sound Hubs424F.sound false 1 Joint.F2300.selected Joint.F2300.complete

end Seven.GateStar.Bank
