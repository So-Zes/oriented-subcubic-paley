module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs533FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1925

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs533F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3368a9187628, 0x1a73513630, 0x16e28cc228, 0x3156e1d8e061,
   0x161988a228, 0x1a326d1418, 0x19b4558631, 0x1a7310d418,
   0x19b3f5b830, 0x186b506230]

def area0 : Nat := 0x3ffffffffdf57bdfbfbfbfddf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1925

namespace Seven.GateStar.Bank

theorem r013533144 : AllLabels ⟨0,1,3⟩ ⟨5,3,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs533F.fits Hubs144F.fits Hubs013N.sound Hubs533F.sound Hubs144F.sound true 0 Joint.F1925.selected Joint.F1925.complete

end Seven.GateStar.Bank
