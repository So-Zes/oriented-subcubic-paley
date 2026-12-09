module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs135FSound
public import Draft.Core.GateRowsData.Hubs443FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1054

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs443F.chart Hubs135F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x17ab70da61, 0x18ab0d1008, 0x16d1c8d04f, 0x18eb7d4251,
   0x19b434c020, 0x189aad3488, 0x17e391be27, 0x169a247234,
   0x1a6359842c, 0x169a4d1461, 0x1ab3f1a888, 0x19b2e4d024]

def area0 : Nat := 0x9ff6d2377f5def2312ffff4fd1ee7ffec37bffeebbf7ff7ffb7f80000003eff8436ebffffc0007bf3fffb7fbffffffebff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x18a298de0e, 0x17eb25102e, 0x172324da5d, 0x188b5c2c00,
   0x14d1405800, 0x1a8d18d017, 0x1a0c559217, 0x19226c682e,
   0x1509807216, 0x1a1220e42c, 0x16aa18ba3e]

def area1 : Nat := 0x594537e5007f7de9a73685b5f35f5947fff49237ff5955e797b7d5ffd2975fd184d1d700034e7c4f46d75b7d5df4035fff

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨4,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨4,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1054

namespace Seven.GateStar.Bank

theorem r004443135 : AllLabels ⟨0,0,4⟩ ⟨4,4,3⟩ ⟨1,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs443F.fits Hubs135F.fits Hubs004N.sound Hubs443F.sound Hubs135F.sound true 0 Joint.F1054.selected Joint.F1054.complete

end Seven.GateStar.Bank
