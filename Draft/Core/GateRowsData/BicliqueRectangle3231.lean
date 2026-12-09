module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs233NSound
public import Draft.Core.GateRowsData.Hubs334FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3231

def table : Masks.Tables := Masks.Tables.stored Hubs233N.chart Hubs334F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69d4a7abd1667a, 0x6ad0c649a0aa20, 0x68b19649c8d42c, 0x6950c723118270,
   0x6a9056ba04d434, 0x64d0566208c249, 0xd1604e564a288231, 0xd1636f53a984ae08,
   0x68d457ab312410, 0x68b027a379142c, 0x6ab02702991016, 0xcda52f4440e04003]

def area0 : Nat := 0x7ffc000afafdfd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xd0a2ae7652ec2c02, 0x6a94e7ebb06217, 0x632d468accd050, 0x64b15662ecf410,
   0x6a9105da6ce034, 0xd065519701945800]

def area1 : Nat := 0xc600000008006001515428a

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 &&& exteriorArea = Palette.area ⟨2,3,3⟩ ⟨3,3,4⟩ false 0 := by decide +kernel

end Seven.GateStar.Joint.F3231

namespace Seven.GateStar.Bank

theorem r233334214 : AllLabels ⟨2,3,3⟩ ⟨3,3,4⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs233N.fits Hubs334F.fits Hubs214F.fits Hubs233N.sound Hubs334F.sound Hubs214F.sound false 0 Joint.F3231.selected Joint.F3231.complete

end Seven.GateStar.Bank
