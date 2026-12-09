module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs044NSound
public import Draft.Core.GateRowsData.Hubs223FSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2699

def table : Masks.Tables := Masks.Tables.stored Hubs044N.chart Hubs334F.chart Hubs223F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3548d3955876, 0x350732a07004, 0x3508c1c07a02, 0x1731cc7a02,
   0x31866aa09e04, 0x3518d2a8ec3a, 0x3539b429ca3b, 0x18d398e63d,
   0x3518cb85583a, 0x6a319763747a02, 0x692e13a0e82a07, 0x634aa399709204]

def area0 : Nat := 0xd7bd4bd77fc4db0000dffd3fddff37fe5dfd7bd4ffd7fe423d7ff5ff95775ff54bd57627fd52f977ddffd7dfdffb7ffdff

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x318541cc7a02, 0x31a72ab0e83b, 0x320731d07801, 0x2e2709c47a06,
   0x69f0f70b54e83a, 0x63ce23a0e82a07, 0x1732b0e63d, 0x318541ccbc04,
   0x31a56ab0ec38, 0x3518cb85583d, 0x2e1561a0b402, 0x33f711cc7404]

def area1 : Nat := 0x1526000052f9ffe7ff87fc0008ffe5ff9ffe5ff0000088adfd3ee2358000129bbff73d90c600007ff0da3bff235abff

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x614e5528ec5420]

def area2 : Nat := 0x4100000000000000000000000000410000000000004101040000000000000000000000000000000000000000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,4⟩ ⟨3,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,4,4⟩ ⟨3,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2699

namespace Seven.GateStar.Bank

theorem r044334223 : AllLabels ⟨0,4,4⟩ ⟨3,3,4⟩ ⟨2,2,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs044N.fits Hubs334F.fits Hubs223F.fits Hubs044N.sound Hubs334F.sound Hubs223F.sound true 2 Joint.F2699.selected Joint.F2699.complete

end Seven.GateStar.Bank
