module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs023NSound
public import Draft.Core.GateRowsData.Hubs111FSound
public import Draft.Core.GateRowsData.Hubs305FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2204

def table : Masks.Tables := Masks.Tables.stored Hubs023N.chart Hubs305F.chart Hubs111F.chart
abbrev Covered := Masks.Cover ⟨7,49,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x33e913b97643, 0x32f92b390411, 0x33e92af0fe54, 0x2f679a082210,
   0x65eec50a088a22, 0x2f5789102808, 0x320499dc9410, 0x2f557a18c210,
   0x2f176208922c, 0x2cc491689227, 0x650923c12c4012, 0x32d672348220]

def area0 : Nat := 0x15f01680004c2400001ff700ed7fdbf4ffdb8083fc07c0003fffff6ffee6ff7fff7ffffb7

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x33e7db1d7610, 0x612ea663253e20, 0x192bb10449, 0x3094fa082008,
   0x32565abc820a, 0x34c7a9107e08, 0x2d25da088c30, 0x337662846a22,
   0x33e5820c820c, 0x2ec491f08216, 0x526923e10c4013]

def area1 : Nat := 0x20ab0020d00ff05580960000100005c89697ac1f6fb4000000000000000002f5d3f906807fdfc9fef

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,2,3⟩ ⟨3,0,5⟩ false 1 &&& exteriorArea = Palette.area ⟨0,2,3⟩ ⟨3,0,5⟩ false 1 := by decide +kernel

end Seven.GateStar.Joint.F2204

namespace Seven.GateStar.Bank

theorem r023305111 : AllLabels ⟨0,2,3⟩ ⟨3,0,5⟩ ⟨1,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs023N.fits Hubs305F.fits Hubs111F.fits Hubs023N.sound Hubs305F.sound Hubs111F.sound false 1 Joint.F2204.selected Joint.F2204.complete

end Seven.GateStar.Bank
