module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs112FSound
public import Draft.Core.GateRowsData.Hubs134FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1001

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs134F.chart Hubs112F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3538eb94ec02, 0x3518d3995872, 0x3568eb91563d, 0x6a31e712b95a76,
   0x355722ace601, 0x3568e9c87202, 0x3568f390e639, 0x632e456aa4e43d,
   0x6a6d5568f80602, 0x31d732b0e403, 0x352722b4e639, 0x351722ac7a06]

def area0 : Nat := 0x8ff06182733fee1e85bbbfffe43b05388625fd43dabff6ffe8ff06182733fee1e85bbbfffe43b05388625fd43dabff6ffe

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ad1d632a0a24a, 0x3568c3995672, 0x31d722887202, 0x355709d87405,
   0x3548cb94e63a, 0xd461aff733214604, 0x356722b0e400, 0x3538e398e439,
   0x31d722b07406, 0x6a6ee621c8721a, 0x5faf6559c8a604, 0x6a2e6439a45404]

def area1 : Nat := 0x72520da022b01240464d503e20180000031b1cc4da420d0c472f7159c037c5710274dd57a60084134000b1ec4d354fd8cf

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a2db641d8d63b, 0x6711d56ab07202, 0x6a71e6b2b4d64e]

def area2 : Nat := 0x3520a0401204b401400000000004010400403400800000ff0252000000204300000000000000000040000000080000000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1001

namespace Seven.GateStar.Bank

theorem r004134112 : AllLabels ⟨0,0,4⟩ ⟨1,3,4⟩ ⟨1,1,2⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs134F.fits Hubs112F.fits Hubs004N.sound Hubs134F.sound Hubs112F.sound true 0 Joint.F1001.selected Joint.F1001.complete

end Seven.GateStar.Bank
