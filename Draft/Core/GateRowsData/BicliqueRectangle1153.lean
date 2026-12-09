module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs011NSound
public import Draft.Core.GateRowsData.Hubs034FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1153

def table : Masks.Tables := Masks.Tables.stored Hubs011N.chart Hubs034F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x187a8c9c2a, 0x1a7bf5ac15, 0x19d458d615, 0x19d459909d,
   0x3016ea145428, 0x1a3300d623, 0x33382a1cb818, 0x33a6e2386408,
   0x180b74c861, 0x19d43d645c, 0x1a443cd62a, 0x187b00c84e]

def area0 : Nat := 0xfffffef9bebfdf0f33fffffff53f7b5d9ceb7fc2c8bfffffffdffeffffffefff3dfffffdffd3fff7fce7fdff67bf5fdace

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a7b20d615, 0x1a7b593a2a, 0x3086eacd0e30, 0x3016a1784820,
   0x19d43c9c2a, 0x2dc6ba1cb81a]

def area1 : Nat := 0x69eca222bd12794124a2269ec00009c000069aca2249e400016d0af43fdaff73fd0fb623508d409c08d43ed8a221fd2df7

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,1⟩ ⟨0,3,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,1⟩ ⟨0,3,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1153

namespace Seven.GateStar.Bank

theorem r011034141 : AllLabels ⟨0,1,1⟩ ⟨0,3,4⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs011N.fits Hubs034F.fits Hubs141F.fits Hubs011N.sound Hubs034F.sound Hubs141F.sound false 2 Joint.F1153.selected Joint.F1153.complete

end Seven.GateStar.Bank
