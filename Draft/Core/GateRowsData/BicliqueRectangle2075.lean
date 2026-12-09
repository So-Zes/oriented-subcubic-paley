module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2075

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd4210fc72b750e38, 0x6910155a1ce65c, 0x66b134f1e8642e, 0x674fc641405c23,
   0xc61bab2509c0b83b, 0xd4274c8541bc6c2e, 0x674ab438ec642a, 0xd0a66e05421cec5c,
   0x6911d6ea90b83d, 0x6ad166e9d8c823, 0x6850f4f2246c10, 0x62cc0379542a08]

def area0 : Nat := 0x25c33eafddbd7fffffffff7fb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc4dc2ca389244602]

def area1 : Nat := 0x48380000000000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2075

namespace Seven.GateStar.Bank

theorem r015000421 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs421F.fits Hubs015N.sound Hubs000F.sound Hubs421F.sound false 2 Joint.F2075.selected Joint.F2075.complete

end Seven.GateStar.Bank
