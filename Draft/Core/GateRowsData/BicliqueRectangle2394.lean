module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs151FSound
public import Draft.Core.GateRowsData.Hubs353FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2394

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs353F.chart Hubs151F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x602f2520c85407, 0x690a432154460e, 0x674eb52200b847, 0x602f24b1386407,
   0x602dd4ea00c85c, 0x6670859190c22e, 0x301792909c07, 0x602eb6ea751c40,
   0x691166ea1c8032, 0x66708642c91424, 0x59eb2470d84016, 0x69101641e43815]

def area0 : Nat := 0x17efe62efbfffaf6fbffff7ba

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x690fa6b320f21c, 0x692de521ac9c07, 0xcce51084a2383017]

def area1 : Nat := 0x101a00000019fb800002a97

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨3,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨3,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2394

namespace Seven.GateStar.Bank

theorem r034353151 : AllLabels ⟨0,3,4⟩ ⟨3,5,3⟩ ⟨1,5,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs353F.fits Hubs151F.fits Hubs034N.sound Hubs353F.sound Hubs151F.sound true 1 Joint.F2394.selected Joint.F2394.complete

end Seven.GateStar.Bank
