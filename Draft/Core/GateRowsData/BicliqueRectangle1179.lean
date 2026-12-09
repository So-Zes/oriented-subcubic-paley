module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs103FSound
public import Draft.Core.GateRowsData.Hubs150FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1179

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs103F.chart Hubs150F.chart
abbrev Covered := Masks.Cover ⟨28,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xbc8f255, 0x19d2381c07, 0x18b3ac380e, 0x199c3a105f,
   0x1a4375588e, 0x1a0ccdbab2, 0x14b14c801b, 0x1842e56487,
   0x15011c521c, 0xc908e23, 0x167a14f24d, 0x187a90e655]

def area0 : Nat := 0xffffffffffffffffffffffffdbee9efe7befffdff7ffffffffdfff7ffffffffffffffffffdffdbfed6d5ffffffffffff7f

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19d459720d]

def area1 : Nat := 0x200080000000000000800000000000000000000800000080

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨1,0,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1179

namespace Seven.GateStar.Bank

theorem r011103150 : AllLabels ⟨0,1,1⟩ ⟨1,0,3⟩ ⟨1,5,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs103F.fits Hubs150F.fits Hubs011N.sound Hubs103F.sound Hubs150F.sound false 2 Joint.F1179.selected Joint.F1179.complete

end Seven.GateStar.Bank
