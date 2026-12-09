module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs013FSound
public import Draft.Core.GateRowsData.Hubs511FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F578

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs013F.chart Hubs511F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2fd51a28a230, 0xd11eae93e944501f, 0xd522afb6226c9021, 0x64cfe73350b030,
   0x6a2dc4e228c203, 0x596a53d0f86e28, 0x68cfd519646005, 0x68cfd519e85003,
   0x68cfd7a28c3006, 0x68cfe6c97cb230, 0x68cfd51a409028, 0x688f57a1448c28]

def area0 : Nat := 0x241a0a0000deb4450f77ff69

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x622cc51a08b028, 0x66cf56d9c4a228, 0x64cd44da187830, 0x662f6451843618,
   0x608dc4aa28602f, 0x654dc589845026, 0x60a923d1445011, 0xd19e8a8198601a04,
   0xce1f6ec4e1fc6818]

def area1 : Nat := 0x82024000023480001880896

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,1,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F578

namespace Seven.GateStar.Bank

theorem r002013511 : AllLabels ⟨0,0,2⟩ ⟨0,1,3⟩ ⟨5,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs013F.fits Hubs511F.fits Hubs002N.sound Hubs013F.sound Hubs511F.sound false 2 Joint.F578.selected Joint.F578.complete

end Seven.GateStar.Bank
