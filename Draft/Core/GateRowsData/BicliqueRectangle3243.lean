module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs335FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3243

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs335F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x356aa390ea00, 0x3549ec6ce439, 0x355702ad5472, 0x31d8cab8e039,
   0x3197238d5606, 0x2e33a8e47000, 0x356aa46dc838, 0x3548e9d4e403,
   0x356701c89800, 0x31d782ace403, 0x3218cb915c72, 0x354551a80600]

def area0 : Nat := 0x7fdbfddff01fffbfeeeeeff01acd7f777bfb7ffffbfffffff80fa0007f7c7fffffdfffff7f3feff77fffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3558138cf002, 0x31b6d9c0c839, 0x354551d8c438, 0x3548cb958870]

def area1 : Nat := 0xa344400000000000000000000000020000091c6b88fe08800

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3243

namespace Seven.GateStar.Bank

theorem r233335114 : AllLabels ⟨2,3,3⟩ ⟨3,3,5⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs335F.fits Hubs114F.fits Hubs233N.sound Hubs335F.sound Hubs114F.sound false 0 Joint.F3243.selected Joint.F3243.complete

end Seven.GateStar.Bank
