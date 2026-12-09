module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs144NSound
public import Draft.Core.GateRowsData.Hubs303FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3186

def table : Masks.Tables := Masks.Tables.stored Hubs144N.chart Hubs303F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨392,1,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a0c05e4b1, 0x199be96487, 0x1963751c13, 0x30f792fd6437,
   0x1a44117279, 0x3247d3ad2c6b, 0x33387c219079, 0x34f8b3748007,
   0x18b2589807, 0x179258d655, 0x333843e9ba8e, 0x19233cf255]

def area0 : Nat := 0x3ffcfff17ed9eb3ffc9781105fef3ffcf7b17ec5ae3dadfff36fc5df96ff1df97fd8cff7fdddff7ffdffb6ffdfff7fc049

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 392) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34f92200ce40, 0x344a0c216296, 0x30867a388e12, 0x32c92375486b,
   0x3163791c1c07, 0x19d3e9d41c, 0x199bad800e, 0x19abe9d61c,
   0x199c914255, 0x33375990aa47]

def area1 : Nat := 0x2f289407ffef7f0002fff0eb9beefffcbf8bfecf6d8a28bda20889ff3a4cc630000db739fc3bf35cc1bf2dacfff37dcdc7

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 392) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,4,4⟩ ⟨3,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨1,4,4⟩ ⟨3,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F3186

namespace Seven.GateStar.Bank

theorem r144303444 : AllLabels ⟨1,4,4⟩ ⟨3,0,3⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs144N.fits Hubs303F.fits Hubs444F.fits Hubs144N.sound Hubs303F.sound Hubs444F.sound false 2 Joint.F3186.selected Joint.F3186.complete

end Seven.GateStar.Bank
