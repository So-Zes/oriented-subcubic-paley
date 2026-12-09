module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F621

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd225101791fcaa31, 0xcb254d2401f0f62d, 0xd228f087928d0c0c, 0x6589f3f97c2209,
   0x66efa66a184412, 0xd1a5908439fcb42a, 0x62edb4b10c3a0c, 0x658f9692709421,
   0xca200c8521184400, 0xc05f2e9398dc2a11, 0x666cd4aa18861a, 0x655086d9fc862d]

def area0 : Nat := 0xdfdc00064fbdfe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5eccd591fcbe29, 0x624c655294a80c, 0x5f2d34e1505e07, 0x688ed4d0d43411,
   0x6acdc4a90c4c21, 0x600e9681d4c215, 0xc2600c6428881c03, 0xd21f4ee55a1c6a0c,
   0xce1f2e2572142802, 0xd19c49f438a8220c]

def area1 : Nat := 0x8000000020200009ba4611

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F621

namespace Seven.GateStar.Bank

theorem r002040154 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs040F.fits Hubs154F.fits Hubs002N.sound Hubs040F.sound Hubs154F.sound false 2 Joint.F621.selected Joint.F621.complete

end Seven.GateStar.Bank
