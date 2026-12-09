module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs441FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F292

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs441F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33a8b1906028, 0x33a4e8c86018, 0x316642745018, 0x34fa3405905c,
   0x1731cc7a04, 0x2d63c98c742a, 0x31b731d8c83d, 0x3486b2a0d654,
   0x3486eb0d4687, 0x308562a50e01, 0x1731cc7a01, 0x30d7ea910e5c]

def area0 : Nat := 0xba6f9c7f7bf7ffdeffffffffdfe77ffeeb99efd7e5e72f78bbeeffdfff9ffffff77fbffffdfffb6ffff9de7d7edf7af59b

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33a80a28c82a, 0x2e1359546a15, 0x33a8eb207604, 0x3568f4515802,
   0x18c1c47604, 0x31c732740a02, 0x3488d375465c, 0x3187eb848204]

def area1 : Nat := 0x8c61d2b7da5719ffebb697a6fb696582f9afd6190ffa4c0008289d0370a7601080ab294a2500100002020001b2ff28f4a1

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F292

namespace Seven.GateStar.Bank

theorem r001131441 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨4,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs441F.fits Hubs001N.sound Hubs131F.sound Hubs441F.sound true 2 Joint.F292.selected Joint.F292.complete

end Seven.GateStar.Bank
