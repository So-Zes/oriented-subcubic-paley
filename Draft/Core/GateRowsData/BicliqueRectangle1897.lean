module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs144FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1897

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs434F.chart Hubs144F.chart
abbrev Covered := Masks.Cover ⟨2,196,2744⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x3549b2a13628, 0x3479b0e05018, 0x3198ab0ce218, 0x3188aaa93630,
   0x3466e228e63e, 0x34e9c2a4a231, 0x31c6d9b86014, 0x2d55497c5021,
   0x2ae311447c28, 0x3158630ce06e, 0x16e28cc228, 0x19b435d862]

def area0 : Nat := 0xdffef3bdffeddff6ef5ffbdbffffdfffddf57eefffdfffffff7feffbd7feffff6ed5df1effffbdfbfdff77ecffffffffff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x1a73513630, 0x2f15399ca249]

def area1 : Nat := 0x8888b000000033fccd702088c72398cb733d8c0321888830000000000000000000000000000000000000000000000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| area1)

theorem complete : Covered exteriorArea :=
  (checked0.join checked1)

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1897

namespace Seven.GateStar.Bank

theorem r013434144 : AllLabels ⟨0,1,3⟩ ⟨4,3,4⟩ ⟨1,4,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs434F.fits Hubs144F.fits Hubs013N.sound Hubs434F.sound Hubs144F.sound true 2 Joint.F1897.selected Joint.F1897.complete

end Seven.GateStar.Bank
