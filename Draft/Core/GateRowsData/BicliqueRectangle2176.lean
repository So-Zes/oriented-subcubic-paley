module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs133FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2176

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs133F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3467ab10c210, 0x17630c8218, 0x34ea33d5466a, 0x19f495c4bb,
   0x15da086230, 0x1a72089230, 0x3364da08c210, 0x31971b80e003]

def area0 : Nat := 0xfffec03fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨1,3,3⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨1,3,3⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2176

namespace Seven.GateStar.Bank

theorem r023133111 : AllLabels ⟨0,2,3⟩ ⟨1,3,3⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs133F.fits Hubs111F.fits Hubs023N.sound Hubs133F.sound Hubs111F.sound false 1 Joint.F2176.selected Joint.F2176.complete

end Seven.GateStar.Bank
