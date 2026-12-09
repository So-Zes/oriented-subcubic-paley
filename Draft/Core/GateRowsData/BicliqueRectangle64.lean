module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs023FSound
public import Draft.Core.GateRowsData.Hubs424FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F64

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs023F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1aa51de0b03e9502811, 0x183be1ce9441974180a, 0x1954857cbc3b1b82611, 0xcf24114752fcce22,
   0xbe1e0c93f1145e0b, 0xcfe43065ba04760c, 0xcf640d15d2d4ec11, 0xcf2652372ae08822,
   0xd4a80f65d2448a1f, 0xc45e0dc4ca14f00f, 0x17b3c160ae2a0d05c11, 0x1a945194b73e0a42201]

def area0 : Nat := 0x58a142050a162c1831e2cf82

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a5c8d4c8d441401a0c, 0xd3643065f0dc3e0c, 0xc45e6782b858220b, 0xbc1347d2b8b0440f,
   0xc45e0a73c15c4c0b, 0xd1de09a3e960360f, 0xcd1fef33c1605e1e, 0xd1dc4994615c4e0f,
   0x1a5c8dc6df5aaa41a0c]

def area1 : Nat := 0x9020c081003040c0000409

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F64

namespace Seven.GateStar.Bank

theorem r001023424 : AllLabels ⟨0,0,1⟩ ⟨0,2,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs023F.fits Hubs424F.fits Hubs001N.sound Hubs023F.sound Hubs424F.sound true 1 Joint.F64.selected Joint.F64.complete

end Seven.GateStar.Bank
