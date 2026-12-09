module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs005NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs130FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1076

def table : Masks.Tables := Masks.Tables.stored Hubs005N.chart Hubs130F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨7,14,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x301521fc0c02, 0x354570e80803, 0x319561d8ea3e, 0x35556aa47c04,
   0x34f879003202, 0x18e388ea16, 0x3558c9d00c01, 0x31e8e38d5c02]

def area0 : Nat := 0x3d6fffffd2fffffd2ffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def exteriorArea : Nat := area0

theorem complete : Covered exteriorArea :=
  checked0

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,5⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,5⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1076

namespace Seven.GateStar.Bank

theorem r005130111 : AllLabels ⟨0,0,5⟩ ⟨1,3,0⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs005N.fits Hubs130F.fits Hubs111F.fits Hubs005N.sound Hubs130F.sound Hubs111F.sound false 2 Joint.F1076.selected Joint.F1076.complete

end Seven.GateStar.Bank
