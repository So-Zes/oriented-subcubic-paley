module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs035FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1668

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs035F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6710d4d94c5026, 0x66d156c9b8602c, 0x5fadc519b8b628, 0x69d0d6bb0cd436,
   0x596c651188a228, 0x3367a9a8a21b, 0x68cbe349843618, 0x3156e1b8ba29,
   0x34e8aa9cca5b, 0x34682b70d230, 0x68cfd6ca28a630, 0x68f156e218c25f]

def area0 : Nat := 0xdbbfeffffbd73ff8f7fedfff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨0,3,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨0,3,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1668

namespace Seven.GateStar.Bank

theorem r013035211 : AllLabels ⟨0,1,3⟩ ⟨0,3,5⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs035F.fits Hubs211F.fits Hubs013N.sound Hubs035F.sound Hubs211F.sound true 2 Joint.F1668.selected Joint.F1668.complete

end Seven.GateStar.Bank
