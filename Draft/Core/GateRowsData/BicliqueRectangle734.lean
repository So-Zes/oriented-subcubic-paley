module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs130FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F734

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs130F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd54ec4f1f0903202, 0xc59c2db4e1d8be24, 0x634e66f268e836, 0x634e54f1d8cc16,
   0x5c2ad529a0762e, 0x63cfe729d06817, 0x688a4379343404, 0x6a11281324702e,
   0xd4e37027335d8aaa, 0xd49ccac50a7c4e06, 0xce222e54a22c2e04, 0xb8da4ae398ec5c25]

def area0 : Nat := 0xff38000ddcafe9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68b1e649b45617, 0x691006baa90a5c, 0x6a71e692b47404, 0x690d2549b47a2e,
   0x68b1e508e86c19, 0xd1204dd381942a02, 0xd42851a56a791e76, 0xd0a6f1c568f43605,
   0xd5604a52805c2801, 0xd0e36a6378b84202, 0xd15fcd7570901404, 0xc5938762f9384804]

def area1 : Nat := 0x12c40006a35816

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F734

namespace Seven.GateStar.Bank

theorem r002130145 : AllLabels ⟨0,0,2⟩ ⟨1,3,0⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs130F.fits Hubs145F.fits Hubs002N.sound Hubs130F.sound Hubs145F.sound false 2 Joint.F734.selected Joint.F734.complete

end Seven.GateStar.Bank
