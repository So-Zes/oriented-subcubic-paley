module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs424FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2639

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs433F.chart Hubs424F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d166b274c816, 0x675137eb750e32, 0x62cdd439701408, 0x69d0f6b274c850,
   0x3166ea90c85c, 0x69f1669b00d628, 0x34f79274f24e, 0x69f0f6b2749e18,
   0x602d6601a09c28]

def area0 : Nat := 0x27af9efe59f9eff59f967f59f

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨4,3,3⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F2639

namespace Seven.GateStar.Bank

theorem r035433424 : AllLabels ⟨0,3,5⟩ ⟨4,3,3⟩ ⟨4,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs433F.fits Hubs424F.fits Hubs035N.sound Hubs433F.sound Hubs424F.sound true 0 Joint.F2639.selected Joint.F2639.complete

end Seven.GateStar.Bank
