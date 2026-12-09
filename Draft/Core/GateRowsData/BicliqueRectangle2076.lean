module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2076

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x65edd5821cb811, 0x3488421cb815, 0x33a8b3ad8032, 0x3336ea90b823,
   0x6751d642386215, 0x3016eac90e2a, 0x5c8c84ea1c641c, 0x34f8b274c847,
   0x674dd320e46407, 0xd3e671a439d0b815, 0x62cc839190b80e, 0x6ad3a559909c2a]

def area0 : Nat := 0xfd7fedf5dbd3ffffffffff8b

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x602d64aa0ca82a, 0x5c8dd4ea1cb839, 0x6ad48641ac2a00]

def area1 : Nat := 0x68002000806f01000000034

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2076

namespace Seven.GateStar.Bank

theorem r015000424 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs424F.fits Hubs015N.sound Hubs000F.sound Hubs424F.sound false 2 Joint.F2076.selected Joint.F2076.complete

end Seven.GateStar.Bank
