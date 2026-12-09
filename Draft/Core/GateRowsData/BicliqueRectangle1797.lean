module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs305FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1797

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs305F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x65b225b9303e13, 0x698f9659f06a1e, 0x6630679ad4a617, 0x5f6f14e1e07e1e,
   0x650c6611f8b40f, 0x67100742448c1e, 0xd2662d95c178b414, 0x66523752c5200f,
   0x678f357a9cb00d, 0x64d0e68a98be1f, 0x65300781f4f80f, 0xd328ef5512441a08]

def area0 : Nat := 0x258b77ed5ca0638d4b87ac7bf

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x65b205f2249821, 0x606ff782e8fa1f, 0x68f2d909e0ae13, 0x624f876240fa0f,
   0x68ad44c248980b]

def area1 : Nat := 0x801381488d3972880

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1797

namespace Seven.GateStar.Bank

theorem r013305121 : AllLabels ⟨0,1,3⟩ ⟨3,0,5⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs305F.fits Hubs121F.fits Hubs013N.sound Hubs305F.sound Hubs121F.sound true 2 Joint.F1797.selected Joint.F1797.complete

end Seven.GateStar.Bank
