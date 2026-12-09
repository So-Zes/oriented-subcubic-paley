module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs133NSound
public import Draft.Core.GateRowsData.Hubs344FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F3016

def table : Masks.Tables := Masks.Tables.stored Hubs133N.chart Hubs344F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1ab3e99e80, 0x356843916402, 0x1791e4aa05, 0x31d72258e440,
   0x333722ace40e, 0x3567d33ce439, 0x3418eb910039, 0x35684390721c,
   0x31d792acf200, 0x3417d3910062, 0x336792acd455, 0x33a9233d003a]

def area0 : Nat := 0x45fd7ffd7fc7ff97fe55fdfff7ffdffd7ffd7ff7ffd7ff7ff97fc5ff13fe5ff17fe5ff15ee5ff97fe5ff97fe5ff97fe5ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x31d661e40c01, 0x1791e4aa03, 0x19d4759e96, 0x2f459aad0040]

def area1 : Nat := 0x335c000d274000e31f09b0003085d2658c6e35e8de125bc9f0b5d0cb0e7c000000003043193fb00410580b5c3be4f7c2dd

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 &&& exteriorArea = Palette.area ⟨1,3,3⟩ ⟨3,4,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F3016

namespace Seven.GateStar.Bank

theorem r133344414 : AllLabels ⟨1,3,3⟩ ⟨3,4,4⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs133N.fits Hubs344F.fits Hubs414F.fits Hubs133N.sound Hubs344F.sound Hubs414F.sound true 2 Joint.F3016.selected Joint.F3016.complete

end Seven.GateStar.Bank
