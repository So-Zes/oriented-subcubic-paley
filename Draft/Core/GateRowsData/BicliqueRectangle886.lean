module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs011FSound
public import Draft.Core.GateRowsData.Hubs141FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F886

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs011F.chart Hubs141F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x31972274e439, 0x31d72300c805, 0x31d71aace415, 0x3568e391564e,
   0x3558eb910e00, 0x3568e9d47223, 0x3568eaa4d639, 0x3528eb595672,
   0x33a8d375585c, 0x3528f390c832, 0x34f72b00c802, 0x3548eb74ec15]

def area0 : Nat := 0xffffffffffffffffffffffffc0000003fdbffeffffffffffeffffffffffffffffffffffffefb30003fbfffff748fffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x34f7fb598008, 0x312602b0e42e]

def area1 : Nat := 0xd295820b1861250083c611384000a184524d694000b1871a50000000000000000000000000000000000000000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨0,1,1⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F886

namespace Seven.GateStar.Bank

theorem r004011141 : AllLabels ⟨0,0,4⟩ ⟨0,1,1⟩ ⟨1,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs011F.fits Hubs141F.fits Hubs004N.sound Hubs011F.sound Hubs141F.sound true 1 Joint.F886.selected Joint.F886.complete

end Seven.GateStar.Bank
