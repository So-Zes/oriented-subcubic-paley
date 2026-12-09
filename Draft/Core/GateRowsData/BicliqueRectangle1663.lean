module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs035FSound
public import Draft.Core.GateRowsData.Hubs112FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1663

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs035F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd15bcba2d8b03e17, 0xcd17c66300fc6c1e, 0xd29fcd55ea2c2e0f, 0xd2618de5294c5c1e,
   0xb193e78379a0ae16, 0x68b0e4f9f8b42b, 0xcdde0d7649f46a2c, 0xc39becb65268660f,
   0xd11a2c6531a0942b, 0x66f0265af8f825, 0x66ec95f1bcb619, 0x61cd94f9a0a025]

def area0 : Nat := 0x1a93f6f5af2e252893202580

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x604db62a30a019, 0x6870c4f1789a14, 0x686fe528b4521a, 0xcd18a882f9403208,
   0xcde2ed4612183208, 0xcfe26bc2f04c160a, 0xd15bc8b2d8b03c0d, 0xcd61cd25a9b4bc17,
   0xcca26d35f22c9a2e, 0xd0dfcc1489e8500b, 0xd026b022f1344e0a, 0xd2604de368c05a24]

def area1 : Nat := 0x34020000100d008d020cac1eb

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨0,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨0,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1663

namespace Seven.GateStar.Bank

theorem r013035112 : AllLabels ⟨0,1,3⟩ ⟨0,3,5⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs035F.fits Hubs112F.fits Hubs013N.sound Hubs035F.sound Hubs112F.sound true 2 Joint.F1663.selected Joint.F1663.complete

end Seven.GateStar.Bank
