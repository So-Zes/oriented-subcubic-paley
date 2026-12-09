module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateFastProducts
public import Draft.Core.GateRowsData.Hubs000FSound
public import Draft.Core.GateRowsData.Hubs015NSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2079

def table : Masks.Tables := Masks.Tables.stored Hubs015N.chart Hubs000F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨98,1,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x62aec4da28c415, 0x602a33d1845018, 0x62ae9721a86c18, 0x6ad36622289230,
   0x3156630cc410, 0x5f8dc59a28c230, 0xbada8b03b8ec6023, 0x68d10773914628,
   0x685056e228c218, 0x69d1c6a308d418, 0x6acfd74b0cc418, 0x68cfd611507218]

def area0 : Nat := 0x35cbdf2d5add7f8dafdd7bfff

theorem checked0 : Covered area0 :=
  Masks.Cover.product (Masks.Product.column 98) hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5f8ab4aa28c218, 0x65cdc50a28c228, 0xcbddcd63b174a228, 0xc1dca89351509c18]

def area1 : Nat := 0x3001c07626cc000

theorem checked1 : Covered area1 :=
  Masks.Cover.product (Masks.Product.column 98) hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,5⟩ ⟨0,0,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2079

namespace Seven.GateStar.Bank

theorem r015000511 : AllLabels ⟨0,1,5⟩ ⟨0,0,0⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs015N.fits Hubs000F.fits Hubs511F.fits Hubs015N.sound Hubs000F.sound Hubs511F.sound false 2 Joint.F2079.selected Joint.F2079.complete

end Seven.GateStar.Bank
