module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs040FSound
public import Draft.Core.GateRowsData.Hubs124FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F618

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs040F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x632f266aa86e2f, 0x63af13e1cc7814, 0x600db511ecb421, 0x624db52190b421,
   0x6510178a1c8c11, 0xc59906b2d1545412, 0xca1e27c288a82800, 0xd21f2ee439182812,
   0x6a919639fcf21b, 0xcb23301793591c47, 0xc05f2e9361342800, 0x6a8aa339548626]

def area0 : Nat := 0x9080d00000bbfc000f7febff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x690c84e1f0be0a, 0x6710178a186414, 0x6ab166a2509407, 0x66cfa73aa4b822,
   0x6a496439185a0c]

def area1 : Nat := 0x44100000801417

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F618

namespace Seven.GateStar.Bank

theorem r002040124 : AllLabels ⟨0,0,2⟩ ⟨0,4,0⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs040F.fits Hubs124F.fits Hubs002N.sound Hubs040F.sound Hubs124F.sound false 2 Joint.F618.selected Joint.F618.complete

end Seven.GateStar.Bank
