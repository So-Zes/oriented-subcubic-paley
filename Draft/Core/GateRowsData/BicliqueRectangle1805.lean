module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs305FSound
public import Draft.Core.GateRowsData.Hubs445FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1805

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs305F.chart Hubs445F.chart
abbrev Covered := Masks.Cover ⟨2,49,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x672ea65a54b41f, 0x5ecea4d2443c1a, 0x6632551214981f, 0xca9ce8d2607c200d,
   0xca61ccb4ca48b013, 0x5ecf150244fc13, 0x662e76da98b41f, 0x6551148930520f,
   0x69b06781f0a60d, 0x6890b6aac1220b, 0xc816291349683c13, 0xbe1e0ec511283c0d]

def area0 : Nat := 0x25cbe6e45af1a0450d0009783

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68b043e17c8c0d, 0x604f158a310c13, 0x61cf049a187e0d, 0x678f4589a4b013,
   0x616f15a9b8b013, 0x672e9501e0be1f, 0x69b04781f09a0d, 0x69b07511b8981e,
   0x65f00752fca60f, 0xbe1b6a6431207e21, 0xc11d4db5e244ba4c, 0xd260d003c1743e0a]

def area1 : Nat := 0x202141800044480f2977405d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0xcc640e73c1643e13]

def area2 : Nat := 0xa00000010000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨3,0,5⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1805

namespace Seven.GateStar.Bank

theorem r013305445 : AllLabels ⟨0,1,3⟩ ⟨3,0,5⟩ ⟨4,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs305F.fits Hubs445F.fits Hubs013N.sound Hubs305F.sound Hubs445F.sound true 2 Joint.F1805.selected Joint.F1805.complete

end Seven.GateStar.Bank
