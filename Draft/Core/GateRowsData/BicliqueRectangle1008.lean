module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs134FSound
public import Draft.Core.GateRowsData.Hubs444FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1008

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs134F.chart Hubs444F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab475c872, 0x1ab391566e, 0x18eaace453, 0x1ab4758c39,
   0x1ab390e439, 0x31d6e310d462, 0x1ab2ace439, 0x34686a6c2002,
   0x3556a1fcc400, 0x18eb90e439, 0x1ab390d400, 0x186b991c01]

def area0 : Nat := 0xfefffdfb37ffff3fffdff7ffecbb631d9ff77df0cffffdffefefffff3bfffffffbfffffffeeff7b5d9efffdc009fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a73915639, 0x1a3434ea39, 0x1ab3915663, 0x1ab370e439,
   0x1aa474e639, 0x192320f24e]

def area1 : Nat := 0x8bf229f49b42b6dad62f983ba0014bfc0848be609200862bfc0b3adb6b1dad64a3b27942980006b5c000c27c0000087afe

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1008

namespace Seven.GateStar.Bank

theorem r004134444 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨4,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs134F.fits Hubs444F.fits Hubs004N.sound Hubs134F.sound Hubs444F.sound true 0 Joint.F1008.selected Joint.F1008.complete

end Seven.GateStar.Bank
