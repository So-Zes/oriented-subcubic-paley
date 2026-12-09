module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs114FSound
public import Draft.Core.GateRowsData.Hubs134NSound
public import Draft.Core.GateRowsData.Hubs343FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3062

def table : Masks.Tables := Masks.Tables.stored Hubs134N.chart Hubs343F.chart Hubs114F.chart
abbrev Covered := Masks.Cover ⟨28,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3366e3011461, 0x34e80b113651, 0x3338438c602a, 0x356a9470e439,
   0x32c843d1d680, 0x35487c352c40, 0x2e4519543806, 0x34e7ea8d1831,
   0x3367eb711451, 0x3568eb89523c, 0x308591843016, 0x3347528cc451]

def area0 : Nat := 0x96ae51d577e57b577dddb777f5df777ddff777cddf94fedfff7acd9f35267fff5ac9483ffedff3f7e7fff7aedff7ffedeb

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x356aac75c4ab, 0x35272238aa07, 0x346a2be99ea3, 0x1a8c715c75,
   0x32467aed6447]

def area1 : Nat := 0x6d700001a00bf0000000000006800000bf00001b5c000dbf40000eb80000bf37bfd0643aedeff4190bf0000dbf4000

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,4⟩ ⟨3,4,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F3062

namespace Seven.GateStar.Bank

theorem r134343114 : AllLabels ⟨1,3,4⟩ ⟨3,4,3⟩ ⟨1,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs134N.fits Hubs343F.fits Hubs114F.fits Hubs134N.sound Hubs343F.sound Hubs114F.sound true 1 Joint.F3062.selected Joint.F3062.complete

end Seven.GateStar.Bank
