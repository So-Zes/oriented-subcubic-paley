module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs304FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2192

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs304F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xcf5deed5b248841d, 0xc7da0b0442182409, 0x681255b240841d, 0xd09f0a14215c2409,
   0x66efc77bb10809, 0xc25a8b64812c441d, 0x6610977ad0f656, 0x63ec54fa188412,
   0x68d1f76a54a412, 0xcee3ede5c2103c12, 0xc7dece7682c54412, 0xb798a842f0cc2410]

def area0 : Nat := 0x110d0000208fdfc0007ffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xbe5ded74215c1208, 0xcfa3ec5291185612]

def area1 : Nat := 0x2100008000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨3,0,4⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨3,0,4⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2192

namespace Seven.GateStar.Bank

theorem r023304112 : AllLabels ⟨0,2,3⟩ ⟨3,0,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs304F.fits Hubs112F.fits Hubs023N.sound Hubs304F.sound Hubs112F.sound false 1 Joint.F2192.selected Joint.F2192.complete

end Seven.GateStar.Bank
