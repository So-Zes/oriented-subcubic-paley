module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs121FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2781

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs030F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33367b008e1c, 0x62cc03591c800e, 0x600dd4b1acaa2c, 0x32c7d2e4b807,
   0x69f0f471001c07, 0x69f166b2751c1c, 0x62ccf601e4aa12, 0x30f4b1e4b80e,
   0x69ecf3e1385a0e, 0x5baa5401688007, 0x658cf5f9908e1c, 0x6830175b59485c]

def area0 : Nat := 0x55bf5bd5ee3e2c48f07ac0a3

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65906813c8f21c, 0x32c923752c1c, 0x34192359725c, 0x5f4cf5a21cb80e,
   0x5acc0401683407, 0x61ef135900521c, 0x686cf401f0b80e]

def area1 : Nat := 0x801a0405100041003246de9

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2781

namespace Seven.GateStar.Bank

theorem r045030121 : AllLabels ⟨0,4,5⟩ ⟨0,3,0⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs030F.fits Hubs121F.fits Hubs045N.sound Hubs030F.sound Hubs121F.sound false 2 Joint.F2781.selected Joint.F2781.complete

end Seven.GateStar.Bank
