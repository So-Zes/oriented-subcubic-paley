module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs335FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3246

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs335F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x356729c80200, 0x3518eb95c87a, 0x3538d394e038, 0x353731c80400,
   0x3538eb915601, 0x35372b90ec32, 0x18eb98e03b, 0x31e702b0e03b,
   0x31d398f47220, 0x351702b4ec38, 0x3568d39588ac, 0x31e8eb90e600]

def area0 : Nat := 0x3754ac07fff90000ed3258000dc0000094064ee03ffffeff78000000000003fdbfffffffffd1577fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x356a8b915602, 0x3539db90ec00, 0x3418d3987620, 0x3518eab07631,
   0x3518d2acec62, 0x2f5731cc8e01, 0x31d399187a01]

def area1 : Nat := 0x3ffce807767900400000023c807f0000000be3eacd00ac000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,5⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3246

namespace Seven.GateStar.Bank

theorem r233335441 : AllLabels ⟨2,3,3⟩ ⟨3,3,5⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs335F.fits Hubs441F.fits Hubs233N.sound Hubs335F.sound Hubs441F.sound false 0 Joint.F3246.selected Joint.F3246.complete

end Seven.GateStar.Bank
