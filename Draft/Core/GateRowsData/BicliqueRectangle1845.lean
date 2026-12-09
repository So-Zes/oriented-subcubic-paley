module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs135FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1845

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs344F.chart Hubs135F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x19b0fc6c18, 0x1a326c3e17, 0x16ba6c7430, 0x186224ea61,
   0x18aa8c4813, 0x1a72a93451, 0x190b68da61, 0x1a2b08c42c,
   0x1861a4c02e, 0x16e13c7c28, 0x19b0f06828, 0x1a73293602]

def area0 : Nat := 0x96be14b965cdebb5f6003324c15c94a4ddb94ae187967edeba6ac51517fc4b1823c5adf7bc5ff36fecab86bc5bde7be429

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x16a160a028, 0x1a637d360b, 0x19b440c00f, 0x1511b4c017,
   0x16ba407e16, 0x181ba98224, 0x16da24c04d, 0x31579b944e17,
   0x19a454ca10, 0x18037c9e24, 0x17835cd430, 0x18ab08c402]

def area1 : Nat := 0x8a1dfd2bf81d21f79dffb6dddd70ae81d62b6bdff1af914512c608b808a21a1482122149800098ea10794aa18f12c41c5

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1741f8a02c, 0x189b0c7026, 0x1a8d393c17]

def area2 : Nat := 0x20188060000c034000000301d0002008000000000000000001109802400000000004424000812c000800610a

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1845

namespace Seven.GateStar.Bank

theorem r013344135 : AllLabels ⟨0,1,3⟩ ⟨3,4,4⟩ ⟨1,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs344F.fits Hubs135F.fits Hubs013N.sound Hubs344F.sound Hubs135F.sound true 2 Joint.F1845.selected Joint.F1845.complete

end Seven.GateStar.Bank
