module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs130FSound
public import Draft.Core.GateRowsData.Hubs244FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F739

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs130F.chart Hubs244F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xce1eed0479ec5a22, 0xc9d38842b12c3411, 0xcc212b44b9506a1a, 0xc49deed4b908520c,
   0xc5ddad8631ecac0c, 0xce1eeb0428d45e07, 0xd0e50fc77a5d065a, 0xc49fcd363295082f,
   0x1a149e24d6631685c09, 0xcc212f7773196829, 0xbb53e7b290d42209, 0xc09a4ac31958441d]

def area0 : Nat := 0x1db6ff5ddd4fffbffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xcc1fcd95a214cc37, 0x193bfda6b43d9586e33, 0x1944259eca4498cac22, 0x19ab194a842a0e85c1d]

def area1 : Nat := 0x8a00004006301

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F739

namespace Seven.GateStar.Bank

theorem r002130244 : AllLabels ⟨0,0,2⟩ ⟨1,3,0⟩ ⟨2,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs130F.fits Hubs244F.fits Hubs002N.sound Hubs130F.sound Hubs244F.sound false 2 Joint.F739.selected Joint.F739.complete

end Seven.GateStar.Bank
