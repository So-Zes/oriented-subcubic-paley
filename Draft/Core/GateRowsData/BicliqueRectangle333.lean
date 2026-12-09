module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs105FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F333

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs105F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd5a32e5, 0xb90e202, 0xd515676, 0xc75543b,
   0x18e8ec0802, 0x1732a86401, 0x18cb20e604, 0xb915c73,
   0x1722a4760c, 0xaacea3a, 0xd5634ac]

def area0 : Nat := 0x5ffefffffffffffffffffbffffffdfffdefdf7efff7ffffff7ffefffffffffffffefffbffffffdffedefdf7efff7ffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F333

namespace Seven.GateStar.Bank

theorem r001140105 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨1,0,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs105F.fits Hubs001N.sound Hubs140F.sound Hubs105F.sound true 1 Joint.F333.selected Joint.F333.complete

end Seven.GateStar.Bank
