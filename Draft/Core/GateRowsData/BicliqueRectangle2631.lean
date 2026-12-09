module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs214FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2631

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs214F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d15611e4d016, 0x604c93c954a227, 0x662df60a890434, 0x66d15762485816,
   0xcd9bedb351844e10, 0xc55a88a3017c4016, 0x68d3791b4d4088, 0x695006a304ce60,
   0x6890c6fb04d437]

def area0 : Nat := 0x25bf96fe5ab977c5fb16ae5fb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2631

namespace Seven.GateStar.Bank

theorem r035433214 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨2,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs433F.fits Hubs214F.fits Hubs035N.sound Hubs433F.sound Hubs214F.sound true 0 Joint.F2631.selected Joint.F2631.complete

end Seven.GateStar.Bank
