module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs415FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1901

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs434F.chart Hubs415F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x6ab1871ab4ec3b, 0x6a91e70aa0e004, 0x6a11e72ab8ea3b, 0x6a719729d87438,
   0x65d1a732b0e23b, 0x6a73282ba96a77, 0x6a119702b47401, 0x6a0f9631f0b022,
   0x6a92272ae0f00b, 0x6a91977398ee3d, 0xd4634e5699d8781f, 0x5ecf1381208c21]

def area0 : Nat := 0x80000000002d5fb18d6592decf6278eff3b7dadf2bfddef7f0000000000008b00029ba6ffc9fa6ff83995e7cbba6fc8feb

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6711c72a551a0a, 0xcfe38e63e150280a, 0xc79fcee240ec1e0d, 0x6a71b72aa0ec3e,
   0x6a71872aa8e810, 0x6a31a72acce63c, 0xd02310c83b990a0a, 0xd49f0e13a928760d,
   0x6a71b541c07404, 0x640e35c1dc160a, 0x65f065e2cd180f, 0x6631a732b52254]

def area1 : Nat := 0xc53408800021b42db334d862394da7b39a52f309f9c000000000137c000305ebfb36fe867a8dce5b8d243b9bb7d

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6a11c789c47422, 0xcaa24e970b24ec46, 0xd4e30993c1881802, 0x6a8e1702b4ec3b,
   0x67f203a950421e, 0x6a0f9751f47c0c, 0x67907739c47a1f, 0x624aa39984a821,
   0x6a8e64e228ee0a, 0x66507732a5180a, 0x681216e1d8a81f, 0x6ab31581ccb438]

def area2 : Nat := 0x212000136c0000802194421009812762848a710941e73008400910eee4a00002030028c3210c20120020213002cc68

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x6711872a611a3b, 0x6531274aa0ec3b, 0x5c6aa489a4a80b, 0x6973283add6a8c,
   0xca1fee553a349435]

def area3 : Nat := 0xc2bc000000100c000202a03800820002000108000000004000000420000000010020008000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F1901

namespace Seven.GateStar.Bank

theorem r013434415 : AllLabels ⟨0,1,3⟩ ⟨4,3,4⟩ ⟨4,1,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs434F.fits Hubs415F.fits Hubs013N.sound Hubs434F.sound Hubs415F.sound true 0 Joint.F1901.selected Joint.F1901.complete

end Seven.GateStar.Bank
