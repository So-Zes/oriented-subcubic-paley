module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs053FSound
public import Draft.Core.GateRowsData.Hubs213FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F198

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs053F.chart Hubs213F.chart
abbrev Covered := Masks.Cover ⟨2,49,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1aaab8b016, 0x191a98e23e, 0x1aa445463e, 0x1aaa20a206,
   0x1aac6cf02c, 0x19ac400a03, 0x16a2b8c003, 0x188aa4fc6f,
   0x1652207811, 0x164a68a026, 0x16baa4781f]

def area0 : Nat := 0x15bb5e2f7afd6ffdff9ebfdef

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨0,5,3⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨0,5,3⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F198

namespace Seven.GateStar.Bank

theorem r001053213 : AllLabels ⟨0,0,1⟩ ⟨0,5,3⟩ ⟨2,1,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs053F.fits Hubs213F.fits Hubs001N.sound Hubs053F.sound Hubs213F.sound true 1 Joint.F198.selected Joint.F198.complete

end Seven.GateStar.Bank
