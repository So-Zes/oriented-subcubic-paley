module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1045

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs344F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x35675b90f255, 0x3568e1c8900e, 0x31d792e51c47, 0x2b9411547206,
   0x356722c8ea0b, 0x356762b5520e, 0x3568e9e4aa39, 0x32b792d48204,
   0x356679c81c00, 0x354a8ae4e408, 0x3244091c0c01, 0x3415ca388820]

def area0 : Nat := 0xa58169d3ff7fff3fffffe7ff5f7dfffbfffbffafffffffff000077e5d757fd0001f7f7ffc71c5df5efb7ffdf7f57f5fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18eac8802a, 0x31d791e48e39, 0x31d592ac801c, 0x356793915655,
   0x324721e47803, 0x354752a8e24c, 0x6a744388f80a01]

def area1 : Nat := 0x299e92b4886d7fd2db1afbdefdb6dffed77e7be1efbeffa0ac8860222ade0002ae9a9feafeab22adea2aea6da9feabe

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1045

namespace Seven.GateStar.Bank

theorem r004344414 : AllLabels ⟨0,0,4⟩ ⟨3,4,4⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs344F.fits Hubs414F.fits Hubs004N.sound Hubs344F.sound Hubs414F.sound true 1 Joint.F1045.selected Joint.F1045.complete

end Seven.GateStar.Bank
