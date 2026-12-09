module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs313FSound
public import Draft.Core.GateRowsData.Hubs535FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2006

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs313F.chart Hubs535F.chart
abbrev Covered := Masks.Cover ⟨28,14,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3418ebacf239, 0x32c7d3915680, 0x356843756415, 0x31d471549807,
   0x35675990640e, 0x2f8471acaa0b, 0x2fa6eb3cfc78, 0x2f2642648e13,
   0x3338eac4aa07, 0x1ab491721c, 0x31d751302c0e, 0x2e456a38f007]

def area0 : Nat := 0x4107ffb0003fe6eef8000ffec9b2fffc9b2fff7e6100000000003ff50003fafff540000003ff5ff7ffa3ffdffe7

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x354963a8ec0e, 0x35699c8e08b2, 0x1843916447, 0x2eb559c8980e,
   0x356791e0aa0e, 0x2eb6b264f20f, 0x2ea49a489005, 0x2f755a446e07,
   0x2fa742b0981c, 0x356922c8e41c, 0x324722387207, 0x341792e42a13]

def area1 : Nat := 0x108000850414117db75400025f640000009fd3000a79e00032890003fbfca27fbbffac000fe4ffadfeaffebdf67e9b

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2dd5c9c0260d, 0x2ea55244780f]

def area2 : Nat := 0x4000000000000000000004001000000000000000004001000400000000000000b4000040002d000002d000010004001

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨3,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨3,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2006

namespace Seven.GateStar.Bank

theorem r014313535 : AllLabels ⟨0,1,4⟩ ⟨3,1,3⟩ ⟨5,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs313F.fits Hubs535F.fits Hubs014N.sound Hubs313F.sound Hubs535F.sound false 2 Joint.F2006.selected Joint.F2006.complete

end Seven.GateStar.Bank
