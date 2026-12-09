module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs323FSound
public import Draft.Core.GateRowsData.Hubs435FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2984

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs323F.chart Hubs435F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xc75c872]

def area0 : Nat := 0x25cb972e5cb972e5cb972e5cb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,2,3⟩ true 1 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,2,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F2984

namespace Seven.GateStar.Bank

theorem r133323435 : AllLabels ⟨1,3,3⟩ ⟨3,2,3⟩ ⟨4,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs323F.fits Hubs435F.fits Hubs133N.sound Hubs323F.sound Hubs435F.sound true 1 Joint.F2984.selected Joint.F2984.complete

end Seven.GateStar.Bank
