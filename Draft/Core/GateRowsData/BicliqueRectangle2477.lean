module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs205FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2477

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs443F.chart Hubs205F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3468ba6cc818, 0x30d6b228c22b, 0x3436e358d661, 0x2dc61a289c25,
   0x33680b606218, 0x3116426d165e, 0x5fedd430d85208, 0x65cc863a89165d,
   0x695016a1945407, 0x602eb6b2805824, 0x2fd78b58a423, 0x34386a84c85a]

def area0 : Nat := 0xaff8291c0049e60003e7b335e0d0e79c000fff4a07bfdebb61ef0290c007df7a00be5b9ffe0d0e79e802fffef0f9fffff7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68eca4397c5a20, 0x33a80afc6416, 0x3156f30d4887, 0x31587a90c425,
   0x33a86a289c19, 0x689056f2246e32, 0x33487b20d632, 0x348652909a2e,
   0x34f6f1ac6218, 0x30b6ea2cd65e, 0x2fd6a294c223, 0x3086e358d62b]

def area1 : Nat := 0x63180402003edf000012c8cb610a65b2759401a0276b39edf36d94110003a4830e012ce003c11882381830a2b6c72ddd39

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x34880a90d616, 0x3358b2fcde5c, 0x3487f359842a]

def area2 : Nat := 0xc38000000030804310020c20000042110e443110800000000000000000010c20000000410000000000400000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2477

namespace Seven.GateStar.Bank

theorem r034443205 : AllLabels ⟨0,3,4⟩ ⟨4,4,3⟩ ⟨2,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs443F.fits Hubs205F.fits Hubs034N.sound Hubs443F.sound Hubs205F.sound true 0 Joint.F2477.selected Joint.F2477.complete

end Seven.GateStar.Bank
