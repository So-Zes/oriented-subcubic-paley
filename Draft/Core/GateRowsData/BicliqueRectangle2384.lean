module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs350FSound
public import Draft.Core.GateRowsData.Hubs445FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2384

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs350F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6890d6da89120d, 0xd35fcd2361483617, 0x66abf4119c6e1f, 0x69b14651e0be28,
   0x5bcca609e09a26, 0x618d245994b02f, 0xce628c550278cc25, 0x689006d30cbe13,
   0x672db5f994b030, 0xc5d8ac25f9a4a426, 0xbd988c1519b09a2f, 0x616f0502186c18]

def area0 : Nat := 0x587e6eeeaf5e0c1a23275793

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x67b15639a49a24, 0x646d24d9a46e17, 0x694f0349786c1b, 0x68f0b3297c9e0d,
   0x6732367264ac2b, 0x5fccb5ba10be11, 0xd0d9cbf491282609, 0xd35b0cc349745626,
   0xb1d8291268cc3608, 0xcd22ef06319c9a24]

def area1 : Nat := 0x1a500090005a36794d7901d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2384

namespace Seven.GateStar.Bank

theorem r034350445 : AllLabels ⟨0,3,4⟩ ⟨3,5,0⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs350F.fits Hubs445F.fits Hubs034N.sound Hubs350F.sound Hubs445F.sound true 1 Joint.F2384.selected Joint.F2384.complete

end Seven.GateStar.Bank
