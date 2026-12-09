module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs153FSound
public import Draft.Core.GateRowsData.Hubs344FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1043

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs344F.chart Hubs153F.chart
abbrev Covered := Masks.Cover ⟨2,196,686⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x1a72c01404, 0x1994192854, 0x1944196a77, 0x173ab0fe45,
   0x1a0474fe14, 0x174a347c04, 0x183bc13621, 0x18ea88ee51,
   0x1a041d8695, 0x1a8b350646, 0x18d3391843, 0x17cbb8860d]

def area0 : Nat := 0xa92c00000026ba0804f633bc08420d046f0bdac000a92e6bafde5759baf3eff109375afdfb758f9ef9defdf7ffe7ffbbfd

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x307722e0c61e, 0x1832f0fe02, 0x1789fca800, 0x197c716a90,
   0x178b89063e, 0x1749848c00, 0x197b69605f, 0x17b3882805,
   0x18939cee29, 0x197c342801, 0x183b0c4202, 0x1a03356a04]

def area1 : Nat := 0x7799d752005dfd15819cdc72fdef54e5dfd71319cdf7bddf4000000000829eaa20bd270200802a7ac8c0a209da786b8c03

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x1a3254721b, 0x171a50f845, 0x1a04512a72, 0x197c1d0c5d,
   0x19c230a82d, 0x18da708c0d, 0x1952f0fe72, 0x33f632c0720b]

def area2 : Nat := 0x5245491000004802431794311050c7340d853450c412414910000aa8400400000000804014289020408000002884285001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨3,4,4⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨3,4,4⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1043

namespace Seven.GateStar.Bank

theorem r004344153 : AllLabels ⟨0,0,4⟩ ⟨3,4,4⟩ ⟨1,5,3⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs344F.fits Hubs153F.fits Hubs004N.sound Hubs344F.sound Hubs153F.sound true 1 Joint.F1043.selected Joint.F1043.complete

end Seven.GateStar.Bank
