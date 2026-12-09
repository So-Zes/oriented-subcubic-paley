module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs433FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2235

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs433F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x192b50a228, 0x1a328cd428, 0x16e30d1431, 0x2fd6a208ea61,
   0x19b4546218, 0x17ab71868a]

def area0 : Nat := 0x1f7f39fc000fffc000fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨4,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨4,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2235

namespace Seven.GateStar.Bank

theorem r023433144 : AllLabels ⟨0,2,3⟩ ⟨4,3,3⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs433F.fits Hubs144F.fits Hubs023N.sound Hubs433F.sound Hubs144F.sound false 1 Joint.F2235.selected Joint.F2235.complete

end Seven.GateStar.Bank
