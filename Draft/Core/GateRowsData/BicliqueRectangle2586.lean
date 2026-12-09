module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2586

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs343F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66cc1531a0aa16, 0xcd9bedb351844e10, 0x68af26a1a0aa2c, 0x694df60a189e13,
   0x6950c6d9b4c01f, 0x66d15762485816, 0xc9246d76a220a208, 0x604c93c954a227,
   0x626d750220f04a, 0x672f06fa791a50]

def area0 : Nat := 0x7bf1efe5fb1efe5fb97ee5fb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2586

namespace Seven.GateStar.Bank

theorem r035343214 : AllLabels ⟨0,3,5⟩ ⟨3,4,3⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs343F.fits Hubs214F.fits Hubs035N.sound Hubs343F.sound Hubs214F.sound true 1 Joint.F2586.selected Joint.F2586.complete

end Seven.GateStar.Bank
