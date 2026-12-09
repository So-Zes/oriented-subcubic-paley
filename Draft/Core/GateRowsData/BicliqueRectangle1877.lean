module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs220FSound
public import Draft.Core.GateRowsData.Hubs404FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1877

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs404F.chart Hubs220F.chart
abbrev Covered := Masks.Cover ⟨2,196,2401⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3548cb80781b, 0x1aa38d5275, 0x3558f46d5c70, 0x3558cba9b638,
   0x352719d8e23e, 0x352702a4500f, 0x3368e3c15c71, 0x354712a8e026,
   0x2e23a8f03e1b, 0x2e570289224c, 0x31c8136d5c70, 0x2e3388f05e0d]

def area0 : Nat := 0x2acf14f2083ff708c3ffffbffabfefddaf7fefffdffefff972acf14f2083ff708c3ffffbffabfefddaf7fefffdffefff97

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x35286ba8700f, 0x18e2a8ea3e, 0x3197132d0206, 0x2fb550f03e05,
   0x33d8cb803e0d, 0x2aa1e0ec5e1f, 0x33d4d8f03e13]

def area1 : Nat := 0x87f8001011987d000000016d804ac0c1d7813640d627d89ef87e8001035903d802100416d804ac24353c136d096a7fc0ed

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,0,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1877

namespace Seven.GateStar.Bank

theorem r013404220 : AllLabels ⟨0,1,3⟩ ⟨4,0,4⟩ ⟨2,2,0⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs404F.fits Hubs220F.fits Hubs013N.sound Hubs404F.sound Hubs220F.sound true 0 Joint.F1877.selected Joint.F1877.complete

end Seven.GateStar.Bank
