module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2634

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d1545184680a, 0x62adc4da28d014, 0x5f2cc51a28f461, 0x69f1551a28640a,
   0xd1d8c6a3090c5a1b, 0x62aec4d9244214, 0x33f631b8b814, 0x66cdc64a6cc221,
   0x67ef66aa1c4e21, 0x665126429cf42c, 0x665056ead53c32, 0xd3e1ecd4a1a0c853]

def area0 : Nat := 0x127138ed671ffff14dfffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2634

namespace Seven.GateStar.Bank

theorem r035433241 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs433F.fits Hubs241F.fits Hubs035N.sound Hubs433F.sound Hubs241F.sound false 2 Joint.F2634.selected Joint.F2634.complete

end Seven.GateStar.Bank
