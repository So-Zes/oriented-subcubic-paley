module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs004NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs211FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F998

def table : Masks.Tables := Masks.Tables.stored Hubs004N.chart Hubs131F.chart Hubs211F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x624db5019cc65f, 0x624b83718c6a1b, 0x67262301445a29, 0x671206314c6a26,
   0x671126e228c23b, 0x6ad368aaad326e, 0x5fae4391a04202, 0x696ff5397c6a2f,
   0x5b2c650214861a, 0x6a7006e289142a, 0x67ed563270c62f, 0x664d4311840e04]

def area0 : Nat := 0x9d84a28e72ef4b9627dab1007d89d306d0bd6a6c234106c03b224c01943c48b242e30bdf3e70b9e2988656340006f10001

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6ad1d4d93c9835, 0x624d56399cb629, 0x68cfd519a05e27, 0x62adb619cc4c05,
   0x60ae962280a229, 0x6a69c430f46e1a, 0x68eff6db197c1b, 0x664dc511846200,
   0x6009c451846a00, 0x6ad12803508831, 0x62b0d64a6cbe10, 0xd1689006ca990a5f]

def area1 : Nat := 0xcc2459a384800008011016e2e00200003080001f913c68108e41a59a1a64600ce1a6901a6c698104670b365259e000208a

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x67f156ab0cc84f, 0x68cea519b8c003, 0x63b026e1c8863d, 0x66cc34da186820,
   0x69d368ab6cd008, 0x66ce44d9a0862f, 0x6ad2682b3cc41a, 0x6ad126e2711402,
   0x673156db0c6404, 0x672c7632710c5f, 0x6711470b111061, 0x66d1e8a9b86826]

def area2 : Nat := 0xa28c209a42ec838809f8b2200000f42e0825a0f7090200c2184114010904501b987241cb78e01c904000e0900009a6c505

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6890645188c200, 0x624e663ab4be29, 0x69b0b6aafcdc53]

def area3 : Nat := 0x4000000000000000000003f81a0110000002000800e080c00c001000221280080010000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 2 &&& exteriorArea = Palette.area ⟨0,0,4⟩ ⟨1,3,1⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F998

namespace Seven.GateStar.Bank

theorem r004131211 : AllLabels ⟨0,0,4⟩ ⟨1,3,1⟩ ⟨2,1,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs004N.fits Hubs131F.fits Hubs211F.fits Hubs004N.sound Hubs131F.sound Hubs211F.sound true 2 Joint.F998.selected Joint.F998.complete

end Seven.GateStar.Bank
