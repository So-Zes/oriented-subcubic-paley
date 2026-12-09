module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs023FSound
public import Draft.Core.GateRowsData.Hubs243FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F52

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs023F.chart Hubs243F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x151a0cf428, 0x17ea8d2471, 0x1a33b1c4a3, 0x17e9648a30,
   0x17ab8d8828, 0x192c71b81f]

def area0 : Nat := 0x2ddfb7fe7db576cddff72edaf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F52

namespace Seven.GateStar.Bank

theorem r001023243 : AllLabels ⟨0,0,1⟩ ⟨0,2,3⟩ ⟨2,4,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs023F.fits Hubs243F.fits Hubs001N.sound Hubs023F.sound Hubs243F.sound true 1 Joint.F52.selected Joint.F52.complete

end Seven.GateStar.Bank
