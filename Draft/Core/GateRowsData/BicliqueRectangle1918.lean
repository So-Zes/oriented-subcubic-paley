module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs445FSound
public import Draft.Core.GateRowsData.Hubs503FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1918

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs503F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6aaaa441c47c1f, 0x31c71ab4e23e, 0x6a91b7137cea0d, 0x3528cb8d5c3c,
   0x632e3550f85e0f, 0x3528daa4e038, 0x3528f38d5475, 0x3558e388e238]

def area0 : Nat := 0x27af3ffd7dbff3d79ffebedff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨5,0,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨5,0,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1918

namespace Seven.GateStar.Bank

theorem r013503445 : AllLabels ⟨0,1,3⟩ ⟨5,0,3⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs503F.fits Hubs445F.fits Hubs013N.sound Hubs503F.sound Hubs445F.sound true 0 Joint.F1918.selected Joint.F1918.complete

end Seven.GateStar.Bank
