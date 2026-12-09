module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs050FSound
public import Draft.Core.GateRowsData.Hubs154FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F154

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs050F.chart Hubs154F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x674c84ea388e07, 0x6751675a38640e, 0x62ceb4e9908e1c, 0xd06411d74b3d2c39,
   0x659246eae54880, 0xd21e4b2519001808, 0x674f6672e8a61a, 0x610f2591ac8e3c,
   0x5e2cf60254a61a, 0x6591674990b811, 0x5fafa67a90f222, 0x69ebf339446e11]

def area0 : Nat := 0x3ffffffffff1baf5ab1c2ffea

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x5d2cf3394c6e2d, 0x6670875b88f24e, 0xbc5546e28914260d]

def area1 : Nat := 0x118000000004600000028c001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F154

namespace Seven.GateStar.Bank

theorem r001050154 : AllLabels ⟨0,0,1⟩ ⟨0,5,0⟩ ⟨1,5,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs050F.fits Hubs154F.fits Hubs001N.sound Hubs050F.sound Hubs154F.sound true 1 Joint.F154.selected Joint.F154.complete

end Seven.GateStar.Bank
