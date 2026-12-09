module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs002NSound
public import Draft.Core.GateRowsData.Hubs130FSound
public import Draft.Core.GateRowsData.Hubs541FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F760

def table : Masks.Tables := Masks.Tables.stored Hubs002N.chart Hubs130F.chart Hubs541F.chart
abbrev Covered := Masks.Cover ⟨7,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x612de4b9781802, 0x6a0cf631ec7422, 0x6a32a682951e25, 0x5dea53d9681207,
   0xd466f1a642b48a3b, 0x630ef3a1006a0c, 0x6a10772a390a09, 0x660f76f22c4401,
   0x612f15a2148c09, 0x64eb4459782204, 0x660e74ba11005e, 0x6a11a76ad06611]

def area0 : Nat := 0x8c00a2038eefa89f0bfb3fff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x62eee561d88409, 0x66118561989622, 0x651187790c1804, 0x6610973b952e22,
   0x654f778b955a45, 0x65f09561fca847, 0x612ef4e1eca81d, 0x6a0f777a95063d]

def area1 : Nat := 0x8400000001654210cb4c001

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 &&& exteriorArea = Palette.area ⟨0,0,2⟩ ⟨1,3,0⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F760

namespace Seven.GateStar.Bank

theorem r002130541 : AllLabels ⟨0,0,2⟩ ⟨1,3,0⟩ ⟨5,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs002N.fits Hubs130F.fits Hubs541F.fits Hubs002N.sound Hubs130F.sound Hubs541F.sound false 2 Joint.F760.selected Joint.F760.complete

end Seven.GateStar.Bank
