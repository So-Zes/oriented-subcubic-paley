module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs035NSound
public import Draft.Core.GateRowsData.Hubs353FSound
public import Draft.Core.GateRowsData.Hubs414FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2611

def table : Masks.Tables := Masks.Tables.stored Hubs035N.chart Hubs353F.chart Hubs414F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x2d667a74f255, 0x18b3c8f255, 0x33387bacf26b, 0x3416db00c840,
   0x348843c8d632, 0x31679200d655, 0x2d65ca390e08, 0x34f8b2751c47,
   0x33a791e49c40, 0x34f9243d9e80, 0x30f67ae50c32, 0x33a87bad1c2f]

def area0 : Nat := 0x1ec65fa3fda00fe32fd1ff98055ffb71fecc6bf8cfffff80fe0002dc7e3ffdb5fd6e3fbffffefffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x324341003c09, 0x308793598047, 0x3243c9408020, 0x2b93c8c8280b,
   0x179274f255, 0x2dc632652040, 0x2cf5ca38aa34, 0x348791ac8e33,
   0x3336eae4d640, 0x32475b58801f, 0x3296b3291c55, 0x2b94ca38260b]

def area1 : Nat := 0x78a000067e800018505800001f5901f40687bffbf60003c80b564d2d93a003efa7bffbf447ddd00b4068

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x2f86b238aa22, 0x3335c9806413]

def area2 : Nat := 0x50004000000000000000000041000000000000000000000005000400000000000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ false 2 &&& exteriorArea = Palette.area ⟨0,3,5⟩ ⟨3,5,3⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F2611

namespace Seven.GateStar.Bank

theorem r035353414 : AllLabels ⟨0,3,5⟩ ⟨3,5,3⟩ ⟨4,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs035N.fits Hubs353F.fits Hubs414F.fits Hubs035N.sound Hubs353F.sound Hubs414F.sound false 2 Joint.F2611.selected Joint.F2611.complete

end Seven.GateStar.Bank
