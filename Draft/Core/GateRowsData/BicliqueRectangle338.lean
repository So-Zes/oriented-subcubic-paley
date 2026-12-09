module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs135FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F338

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs140F.chart Hubs135F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x18a2993c6f, 0x1391bca024, 0x29b2e8e05c11, 0x17235cde17,
   0x1a12591261, 0x34e8cc4ca045, 0x1a435c2e16, 0x165258d451,
   0x1a7c31ca9e, 0x1a2b1d8224, 0x336449c04822, 0x16528c6424]

def area0 : Nat := 0x1fda50f966d9eeb6fddeff7ff94d77b9dff96df9cf97fc40316de5bfdf3e3febaefff7921fdfffdae4ff97dc5f69ffe7be

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x17e369b28a, 0x16b994a02e, 0x19ab29829d, 0x180324ba27,
   0x16528d0a50, 0x1723294224, 0x1ab509b489, 0x1a2cd5aea0,
   0x1a7440b850, 0x186298ce2e, 0x188421ae2e, 0x2fd509c8a046]

def area1 : Nat := 0x6f6fbb9dee505150d0c52cfeef755e40000434e3b86f618f4bf8b3ce739cdf24a169d4434928f37d92f0e613fdc7792df

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F338

namespace Seven.GateStar.Bank

theorem r001140135 : AllLabels ⟨0,0,1⟩ ⟨1,4,0⟩ ⟨1,3,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs140F.fits Hubs135F.fits Hubs001N.sound Hubs140F.sound Hubs135F.sound true 1 Joint.F338.selected Joint.F338.complete

end Seven.GateStar.Bank
