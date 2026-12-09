module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs124FSound
public import Draft.Core.GateRowsData.Hubs230FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F438

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs230F.chart Hubs124F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6751a7b3c52a7c, 0x6510780a30b021, 0x6752a9021c3e0d, 0x5f2e7582545e0a,
   0x67ef15c20cc813, 0x65ef9772c0e646, 0x67b066799cb44a, 0x68f3a8cb38c84e,
   0x651077b230421b, 0x602e76b250f214, 0x655164e9e0280a, 0x59cc8419e4c05a]

def area0 : Nat := 0x7dfb46edce3e2fdfb366c5eb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6a8d653a750632, 0x62cff642a8d645]

def area1 : Nat := 0x80c20602100000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨2,3,0⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨2,3,0⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F438

namespace Seven.GateStar.Bank

theorem r001230124 : AllLabels ⟨0,0,1⟩ ⟨2,3,0⟩ ⟨1,2,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs230F.fits Hubs124F.fits Hubs001N.sound Hubs230F.sound Hubs124F.sound true 0 Joint.F438.selected Joint.F438.complete

end Seven.GateStar.Bank
