module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2629

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33a792750055, 0x6831675a651c11, 0xd062ceb359702c14, 0x33a8b33cf255,
   0x67516792e4c808, 0xd3e48d423880180a, 0xc3d728e288502208, 0x61ec85f2e51c14,
   0x682f24e90c8025, 0x66708602dcf216, 0x67525921e46427, 0x69f0f642751c47]

def area0 : Nat := 0x5ef17b948314bd50916b548f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd127501791a0aa43, 0x31679274f240, 0x674f85ca388e0c, 0x69f1667ae4f208,
   0x6750f75b011c32, 0x667244391c3411, 0x6912482320f226]

def area1 : Nat := 0x220410802220d2210e1b4

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2629

namespace Seven.GateStar.Bank

theorem r035433151 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs433F.fits Hubs151F.fits Hubs035N.sound Hubs433F.sound Hubs151F.sound true 0 Joint.F2629.selected Joint.F2629.complete

end Seven.GateStar.Bank
