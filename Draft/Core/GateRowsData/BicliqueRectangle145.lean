module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs045FSound
public import Draft.Core.GateRowsData.Hubs213FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F145

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs045F.chart Hubs213F.chart
abbrev Covered := Masks.Cover ⟨2,686,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb69125d, 0xc4d8465, 0xbf1ae2e, 0x16b9bc7217,
   0xd31949e, 0x1721bca024, 0x19a3251450, 0xcd62036,
   0x1889a07c0b, 0x19ac311001, 0x181304a217, 0x16ba68a00a]

def area0 : Nat := 0xf7effbbf7effeb07aff7ffe22fedbffee9eff3f3ff77fffffd7fc02fff47fffc7cfcf3efefda9f7bfeffffbf3cfff7efedbbadbbffebfebf5fffdfff6ffffbf7ffffff7fc3fbfffffff97fedffffffffffeffffbfdffefdfef7fe6ff6ee7ff6f3dbf84f7fdf7ebdfcfcf6807ffffe3ffe7fffffff6f2ff377577f00efd79f9e7fd3bdeefdffffe7effedffeeff9fffffffebffd67fffffbbffbaff7edfffffffbffff5fffff6f6ff73fffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a5298d42e, 0x19d4d238ae, 0x18135c6e2e, 0x1a139592aa,
   0x1a2b296a24, 0x16b9c8a02e, 0x188ac0de34, 0x187c307805,
   0x16531d8271, 0x1a8d29c4c2, 0x18ea85125d, 0x1a2c310624]

def area1 : Nat := 0x1843f0468b804b1210b80fffc48a01fe17f01f8ff6fc537c01c7ffce69780779cb7ffefe5f8de017af6ede00580df0b746ffffd7feffc03ebefff7eff00f107d34a7e11ce74daf7b3a71a6b91f7dbe04d1210f80ba67f8801ec069dc2bf80bdfff7ffe2007fff0ffe59b7ffdfd37fecffff6bf9fbdefff51ffbfffe03fefd7bbffd8bfefffbfffb9efffdfe5fefe6fdfb73cff7e7c2ffffffffffff737fcdfff8829bf7effe263467fedc9f

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1652b13c88, 0x18db285802]

def area2 : Nat := 0x8500002e1401d2a0001d93012e8000164400fb04000f9b0000000000000025d00002c8800a140000b8700140000030000598200058d0014000001624002140000b810034a8000768c05e0003f46ee000000000000009c0005eb87800000000000000000025000000000000000000000000000000000004b002402700017ae1e02200015a2040000000d40b1008800046ae5c01e0001f062c02300011a347

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,4,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,4,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F145

namespace Seven.GateStar.Bank

theorem r001045213 : AllLabels ⟨0,0,1⟩ ⟨0,4,5⟩ ⟨2,1,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs045F.fits Hubs213F.fits Hubs001N.sound Hubs045F.sound Hubs213F.sound true 2 Joint.F145.selected Joint.F145.complete

end Seven.GateStar.Bank
