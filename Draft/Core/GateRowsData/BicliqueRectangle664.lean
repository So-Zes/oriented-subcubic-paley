module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs043FSound
public import Draft.Core.GateRowsData.Hubs213FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F664

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs043F.chart Hubs213F.chart
abbrev Covered := Masks.Cover ⟨7,14,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18138c3203, 0x1530f85618, 0x1a11b47005, 0x188aa41606,
   0x1aa2787c03, 0x19ab255405, 0x1a926ccc27, 0x1a29d44801,
   0x1530f83e19, 0x1813811617, 0x1a2a844e03, 0x1530f84e05]

def area0 : Nat := 0xa606dd3acefdffffeffffefe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1aa1c46806, 0x18135c701e, 0x1a1b255421]

def area1 : Nat := 0x6100000001145

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨0,4,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨0,4,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F664

namespace Seven.GateStar.Bank

theorem r002043213 : AllLabels ⟨0,0,2⟩ ⟨0,4,3⟩ ⟨2,1,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs043F.fits Hubs213F.fits Hubs002N.sound Hubs043F.sound Hubs213F.sound false 2 Joint.F664.selected Joint.F664.complete

end Seven.GateStar.Bank
