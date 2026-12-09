module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F903

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31c712a47c05, 0x3528cb8d5c75, 0x2e2571d47803, 0x3528c9d47806,
   0x3558e38d543e, 0x3568e31c1c06, 0x2f2559040a02, 0x2d15ca380a02,
   0x2e2571c4be05, 0x30867ab8e405, 0x3548cb88e03e, 0x3528db955006]

def area0 : Nat := 0xbf2ff9bfe2ff8bff2ff9bff6fd8bff2efcb922ff8bff2ed93b6affbbfe6ffaffeeff9bfeffd8bfe2efaff6aff9bfeeef9b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x355712187803, 0x3418eb90e455]

def area1 : Nat := 0xff27d09f6243c02501341250350900000006d07341d627f892d0010024003c02501341250000000000006d073410000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F903

namespace Seven.GateStar.Bank

theorem r004011414 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs414F.fits Hubs004N.sound Hubs011F.sound Hubs414F.sound true 2 Joint.F903.selected Joint.F903.complete

end Seven.GateStar.Bank
