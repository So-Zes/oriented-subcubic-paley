module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs355FSound
public import Draft.Core.GateRowsData.Hubs413FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3027

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs413F.chart Hubs355F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x356a6c2d566a, 0x2e462228e461, 0x3398a36d88be, 0x31d7eb0d5662,
   0x31d8ab0ce46a, 0x31d86b50c239, 0x314843706e0e, 0x3569cb10d239,
   0x3326da18600a, 0x19b4561a31, 0x356a7389443c, 0x35686bf5a859]

def area0 : Nat := 0x5ffef877fffffff38ff9ffeff797deff9ef775ee3b5ffcfe75e7c7bb7fffffbf6aff9ffeff7bfce7f92b765eebb5f7c7eb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3449642da896, 0x2b25019cc21c, 0x3368aa287231, 0x2e46a1847228,
   0x2dc6a2289c31, 0x34d7d2892c6a, 0x31472218e418]

def area1 : Nat := 0xeb3cea84b81e494426c4335024281b27d49e13afeb5fb4aca4100000db608ca5d83dca774b7f8d329ce2752375a5d40848

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨4,1,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨4,1,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3027

namespace Seven.GateStar.Bank

theorem r133413355 : AllLabels ⟨1,3,3⟩ ⟨4,1,3⟩ ⟨3,5,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs413F.fits Hubs355F.fits Hubs133N.sound Hubs413F.sound Hubs355F.sound true 1 Joint.F3027.selected Joint.F3027.complete

end Seven.GateStar.Bank
