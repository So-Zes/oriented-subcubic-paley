module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs340FSound
public import Draft.Core.GateRowsData.Hubs411FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F869

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs340F.chart Hubs411F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31e569f47620, 0x2b33b1643c02, 0x17a2607612, 0x193bcd5841,
   0x1949d8b21d, 0x32e8d395581e, 0x1a83b0f60f]

def area0 : Nat := 0x22de0000535fffdd7ffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨3,4,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨3,4,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F869

namespace Seven.GateStar.Bank

theorem r002340411 : AllLabels ⟨0,0,2⟩ ⟨3,4,0⟩ ⟨4,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs340F.fits Hubs411F.fits Hubs002N.sound Hubs340F.sound Hubs411F.sound false 2 Joint.F869.selected Joint.F869.complete

end Seven.GateStar.Bank
