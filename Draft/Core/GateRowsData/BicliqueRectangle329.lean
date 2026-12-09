module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs025FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F329

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs025F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x353972e56676, 0x640ec560400c04, 0x2f2762a02004, 0x3502a924400f,
   0x325833895a08, 0x5e8e54a9e8e43d, 0x350711649204, 0x295491504808,
   0x5ca74230702008, 0x2ec46994200d, 0x2f42c8ec4002, 0x3203b1649204]

def area0 : Nat := 0x6d2108043c84e04107dbbfe41091f3cd6b0674b7924b400a16f019b063c0ce30085d315a418b1214002346c1bb36b44de

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5ca8c118401006, 0x3502c8e84014, 0x3538e2b42008, 0x31a491c49204,
   0x658ec641e8ec40, 0x6ab196d24c7c3a, 0x634f23a8800401, 0x32482acd5a3b,
   0x32c76368f474, 0x35597415665a, 0x32a5da00ec08, 0x318491e43c08]

def area1 : Nat := 0x148ecaa8cf4100808e0010da829a841426192ccc620ca810116d00ba0455dd7b6ac41127a848304539ef8484cd312695bf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x32e8d2d4ea20, 0x6a8e3572b4ca08, 0x6a8e669330f441, 0x3419747a0ae5,
   0x3549f3b16a10, 0x326671e4e859, 0x33e92c681004, 0x318411e87a06,
   0x3547ab992841, 0x292230802008, 0x2ec460802008, 0x2e7248802008]

def area2 : Nat := 0x10e2008d4740c8a8ac04001fa009c1362fa29b80cc02a849c06de4ba0c70086108009020800000b78460024209a26fa0b6

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x3187a1e44008, 0x3503d1544010, 0x31b499d87420, 0x630923903c1002,
   0x64d1b551d4e85d, 0x6a8f571b855c89, 0x67ce25dab01004, 0x6a751391684001]

def area3 : Nat := 0xdc072b0e64f4f16946103de063a0000d6f049000019e000110c2002104000000000080020000187400000800080000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F329

namespace Seven.GateStar.Bank

theorem r001140025 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨0,2,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs025F.fits Hubs001N.sound Hubs140F.sound Hubs025F.sound true 1 Joint.F329.selected Joint.F329.complete

end Seven.GateStar.Bank
