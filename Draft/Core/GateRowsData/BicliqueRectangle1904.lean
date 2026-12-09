module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs434FSound
public import Draft.Core.GateRowsData.Hubs514FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1904

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs434F.chart Hubs514F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x68aa6369845018, 0x68b0269a286018, 0x669156fa206228, 0xd39c4ca4d9444e02,
   0x62ad4619a86216, 0xc55c0da60aa11461, 0xcda1a6a1e0d82c04, 0xc55a8c3389945801,
   0x604dc5313c6028, 0x66cc3551947e27, 0x68cfd6fb48b22e, 0x6a94e8ab28fc16]

def area0 : Nat := 0x52d1495c6de7db135169f000158d9e6c59fd2297dfdfcf7d73fd03b80e60edb2690ac2184cff30eb8ff73b70ade1efcff9

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x6330d65a6c6c2c, 0xcda310c6e224e061, 0xd15ca9a491805018, 0x5faa33d1809a24,
   0xcda1ada4d94c5c21, 0x68cf44d9f0d217, 0x6691c6fa98a250, 0x5f2f34d220900a,
   0x66d156cb0cd436, 0x68b025daa0e017, 0x66d2d5ba28ba18, 0x64aaf531b49e24]

def area1 : Nat := 0x843c92a0000000a44c00014c48320012911b40c20014fc90ba18c429942d104026c1084456c82d4b510914251050002d6b

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x65b236d2f5764f, 0xd29b8d34f228ba3b, 0xcb5c0a6459e05c17, 0xcda2ada46220e060,
   0x66910371445e18, 0x69d156a26cca5b, 0x69d1481308c410, 0x6990d622994020,
   0x604e3531b43017, 0x68b11549bcd460, 0x68cfd6e28d1030, 0x6209a431186c1e]

def area2 : Nat := 0x1cac1000db096a882e36d1d8892025ea20b08080010220082000000010094c9823c02a4021044532e48484880e8

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0xcda38d1531406a33]

def area3 : Nat := 0x2000000000000000000002000000000000000000000000000000000000000000000000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F1904

namespace Seven.GateStar.Bank

theorem r013434514 : AllLabels ⟨0,1,3⟩ ⟨4,3,4⟩ ⟨5,1,4⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs434F.fits Hubs514F.fits Hubs013N.sound Hubs434F.sound Hubs514F.sound true 2 Joint.F1904.selected Joint.F1904.complete

end Seven.GateStar.Bank
