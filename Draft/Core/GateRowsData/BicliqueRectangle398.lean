module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs105FSound
public import Draft.Core.GateRowsData.Hubs143FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F398

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs143F.chart Hubs105F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xb915c73, 0xd5a32e5, 0xd515676, 0xd55cca9,
   0xd55cc39, 0x9c87801, 0xd4a363d, 0x1ab1c8e202,
   0xc715c73]

def area0 : Nat := 0xfff5ffffdbffffffffffffffed2bef3f9fefffdff7ffffffffff5ffffdbffffffffffffffed2bef3f9fefffdff7fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F398

namespace Seven.GateStar.Bank

theorem r001143105 : AllLabels ⟨0,0,1⟩ ⟨1,4,3⟩ ⟨1,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs143F.fits Hubs105F.fits Hubs001N.sound Hubs143F.sound Hubs105F.sound true 0 Joint.F398.selected Joint.F398.complete

end Seven.GateStar.Bank
