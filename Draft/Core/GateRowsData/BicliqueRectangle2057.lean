module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2057

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd4e30d7551bc7c3d, 0x6a73589a786c18, 0xd423310719d8e83c, 0xc79c0ad551d06c17,
   0x5b8d4381747c24, 0x5c0da451bc702e, 0xcd5caae3a1c4762e, 0x68cfc7235cc217,
   0x5b8d7381747024, 0x6a53586bf5943c, 0x6ab13389bc6018, 0x68d1b3b1a8b817]

def area0 : Nat := 0x2ddbd6fd7ffd635daf5ffd7ae

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a6e5519d07024, 0xb954889308902e0c]

def area1 : Nat := 0xa80000000069

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2057

namespace Seven.GateStar.Bank

theorem r015000145 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs145F.fits Hubs015N.sound Hubs000F.sound Hubs145F.sound false 2 Joint.F2057.selected Joint.F2057.complete

end Seven.GateStar.Bank
