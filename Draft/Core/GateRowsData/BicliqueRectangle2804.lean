module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs045NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs333FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2804

def table : Masks.Tables := Masks.Tables.stored Hubs045N.chart Hubs333F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69d156a30d3446, 0x6a71a669fca215, 0x6a2e7499d09c0a, 0x66ccc521e8c221,
   0x62aec4d9244214, 0x62adc4da28d014, 0x5ead6562307421, 0x64d1a709ac8c14,
   0x67ef5669f0a22a, 0x5f2d6519e8c208, 0xd3e2ae14610c1407, 0x66d0170aa11814]

def area0 : Nat := 0xd5b9efb5dbd26c68da2aeceb

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x63ccd561a8862a, 0x69ee54a1cc620a, 0x68cf45c2506208, 0x664dc51988c051,
   0x67f2580bad0e5c, 0x69d0f73b04fe14, 0x6950d66b008c21, 0xd3a8cdc619fcda10]

def area1 : Nat := 0xcc6019c00046401039406981

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,4,5⟩ ⟨3,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2804

namespace Seven.GateStar.Bank

theorem r045333241 : AllLabels ⟨0,4,5⟩ ⟨3,3,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs045N.fits Hubs333F.fits Hubs241F.fits Hubs045N.sound Hubs333F.sound Hubs241F.sound false 2 Joint.F2804.selected Joint.F2804.complete

end Seven.GateStar.Bank
