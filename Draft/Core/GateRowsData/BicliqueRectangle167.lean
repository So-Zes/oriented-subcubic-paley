module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs050FSound
public import Draft.Core.GateRowsData.Hubs421FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F167

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs050F.chart Hubs421F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x67501792c88e15, 0x66701643010040, 0x6750175a38680e, 0x690c94e9acb016,
   0x691015ca20b817, 0x69f0867a910032, 0x69108792c8c816, 0x69f0f4f190c040,
   0x6912486290c824, 0x690c94ea388e07, 0x69f136fb3d8032, 0x68b3d87bc86c10]

def area0 : Nat := 0x5ff9f3dddbfffffcbfeefdea

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ad01521e8a224]

def area1 : Nat := 0x41

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F167

namespace Seven.GateStar.Bank

theorem r001050421 : AllLabels ⟨0,0,1⟩ ⟨0,5,0⟩ ⟨4,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs050F.fits Hubs421F.fits Hubs001N.sound Hubs050F.sound Hubs421F.sound true 1 Joint.F167.selected Joint.F167.complete

end Seven.GateStar.Bank
