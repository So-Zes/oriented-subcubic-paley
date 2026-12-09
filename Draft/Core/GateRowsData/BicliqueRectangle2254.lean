module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs024NSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2254

def table : Masks.Tables := Masks.Tables.stored Hubs024N.chart Hubs000F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x684d4351845c06, 0x68d1e611c04817, 0xd09e4a3418ec5c24, 0x55c8a39970a004,
   0x68cc4619c0ca17, 0xd19f8ce3b1544817, 0x602ca509405c05, 0x632d7280c45c17,
   0xd09ccad321144805, 0x68ca1351842e11, 0x684dc449d87a24, 0x5f8e56d1ccc217]

def area0 : Nat := 0x184645c4000ddec000fdffe7f

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5cca145174762e, 0x5ccd757194ba24, 0x68d1b3b1a8b817, 0x590a33a9bca024,
   0xd3a6b18379407405, 0xd49c076280f47428]

def area1 : Nat := 0x41000000026f800002901a0

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,4⟩ ⟨0,0,0⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2254

namespace Seven.GateStar.Bank

theorem r024000145 : AllLabels ⟨0,2,4⟩ ⟨0,0,0⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs024N.fits Hubs000F.fits Hubs145F.fits Hubs024N.sound Hubs000F.sound Hubs145F.sound false 1 Joint.F2254.selected Joint.F2254.complete

end Seven.GateStar.Bank
