module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs034NSound
public import Draft.Core.GateRowsData.Hubs241FSound
public import Draft.Core.GateRowsData.Hubs434FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F2445

def table : Masks.Tables := Masks.Tables.stored Hubs034N.chart Hubs434F.chart Hubs241F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66d1553a28c208, 0x68f156e26d1410, 0x602fc6a188b418, 0xd1a50dd35184b22d,
   0x64cc13710c5422, 0x697206eb396616, 0x6873664300dc5a, 0x62cf951a28f461,
   0x6650e82af86a29, 0x61abb51a30c851, 0x67ef443970a412, 0x68f0e66b21862a]

def area0 : Nat := 0x6d04cb13f44cf82680f8049245b17fe1ff936c5bf03285ff24b865595b48231574168032a7ff02ee5df95745bf176c9ff

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc55a8cc5da9cf830, 0xbe5bc9c30948521d, 0x66506642d4c861, 0x690f766a28cc15,
   0xd1e7cf14d9448228, 0x66506632d45a27, 0xcda4aff411a8b418, 0x592a73e1506408,
   0x5f2d64ea2ca42d, 0x665056ead53c32, 0x69ef1499acba43, 0xc55eacd61a28a641]

def area1 : Nat := 0x1cac000000000015a410017fc161048071014201041cac00037df9ff02795fe02d85f615ce0ae77f04f213c88d617bcc33

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69d0d4da48a21a, 0x68d3e73b21866a, 0x6511683bb09e2d, 0x67f055f21d0627,
   0x697065f2ccc61a, 0x6650e5a9ac6618, 0x654b8491b0bc1a]

def area2 : Nat := 0x12506dc1b404824ff00001e496dc1b68ffc32d024c0910000250000000000012510001271494025800000000000210

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def exteriorArea : Nat := (area0 ||| (area1 ||| area2))

theorem complete : Covered exteriorArea :=
  (checked0.join (checked1.join checked2))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 &&& exteriorArea = Palette.area ⟨0,3,4⟩ ⟨4,3,4⟩ true 2 := by decide +kernel

end Seven.GateStar.Joint.F2445

namespace Seven.GateStar.Bank

theorem r034434241 : AllLabels ⟨0,3,4⟩ ⟨4,3,4⟩ ⟨2,4,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs034N.fits Hubs434F.fits Hubs241F.fits Hubs034N.sound Hubs434F.sound Hubs241F.sound true 2 Joint.F2445.selected Joint.F2445.complete

end Seven.GateStar.Bank
