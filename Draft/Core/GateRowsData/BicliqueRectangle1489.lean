module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs012NSound
public import Draft.Core.GateRowsData.Hubs030FSound
public import Draft.Core.GateRowsData.Hubs412FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1489

def table : Masks.Tables := Masks.Tables.stored Hubs012N.chart Hubs030F.chart Hubs412F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x5eeed4612c3809, 0x677338fad0ac14, 0x64eeb66a109614, 0x66509769ec421d,
   0x60cf260ad08c09, 0x5ce944712c5812, 0x60cef5a12c1409, 0x5da97471fc840a,
   0x5eee74ba10f60a, 0x5ce974792c2407, 0x650ef759183814, 0x660b5479582812]

def area0 : Nat := 0x377f17eef8b7f0dbcb32e6182

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x610b54d230aa09, 0x6693273ac8f212, 0x5eed04791c8621, 0x67f1f779683a09,
   0x67f0877bb4f20a]

def area1 : Nat := 0x8002000018262d288708c09

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,2⟩ ⟨0,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1489

namespace Seven.GateStar.Bank

theorem r012030412 : AllLabels ⟨0,1,2⟩ ⟨0,3,0⟩ ⟨4,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs012N.fits Hubs030F.fits Hubs412F.fits Hubs012N.sound Hubs030F.sound Hubs412F.sound false 2 Joint.F1489.selected Joint.F1489.complete

end Seven.GateStar.Bank
