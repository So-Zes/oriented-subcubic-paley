module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs001NSound
public import Draft.Core.GateRowsData.Hubs131FSound
public import Draft.Core.GateRowsData.Hubs145FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F274

def table : Masks.Tables := Masks.Tables.stored Hubs001N.chart Hubs131F.chart Hubs145F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x66b218a2fd3c67, 0x69f136e99c782d, 0x691006baa8c85b, 0xd08e868238d8480e,
   0x6a4d7541a06024, 0x699106bb205c02, 0xcd22b0071b295485, 0x5c2a8449847003,
   0xd4e35026bb1d7e67, 0xd1633106aa28ce3c, 0x6a0da451c07406, 0x69513641a8ce61]

def area0 : Nat := 0xca79800020bd2a0c20d20def00002480000ee30000ca6bd22840540120016d35807b8f62080000000000fe340006209ed3

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x68d358f38d8217, 0x5fae5632b9482e, 0x622a21d0d85426, 0xd1236d96bab93631,
   0xcd6190260990a032, 0x630e06e1d0ba05, 0x620c2280c84804, 0x698c2379902e01,
   0xd5222d95126c7c36, 0xcd9b869268d86424, 0xd4e9b026eb5c6e32, 0xd19cca4348a82e02]

def area1 : Nat := 0xc039004390031008427d56708a4000000005940105b48b29cc814000b084d2008001009e5000000022900000584b886b25

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x636fd72aa8e62e, 0x630d7548ec6003, 0x6a8d43514c5c1a, 0x6726f280d86017,
   0x61cc76114c7624, 0x68d355021cce17, 0x6a0e2449aca01b, 0xce626ca5f0f86c01,
   0xd4e38d4288f84804, 0xd328cc75f1b84817, 0x6793989c2d3c37, 0x684ca449acba3d]

def area2 : Nat := 0x180184000017d50800b0842118400400000aea90840000000a4a79c9a00374d4800fbc4b0584004200008ec84809d27189

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x632d4371445a24, 0x68d1b809d8c617, 0x6a54f531bc4818, 0x5feda692245e01,
   0x58ca8539a4a02e, 0x696dc351446c2e, 0x6a1476e224e806, 0x68ca4350dc3017,
   0x690fd6a19c602e, 0x5ca9d449842e01, 0x66d16548d05c15, 0x6a71c6bb214024]

def area3 : Nat := 0x800990031045208801c02ff9494002022004800400e914000ed072012081c81940434802a000008024110900080fa54000

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd126d194d1d4ca5b, 0xc01cadc3b0e84806, 0xd566d0071ab87236]

def area4 : Nat := 0x80054500000410424400002000000000010000400000034510000000000000000000000000000000000000000000000000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| (area3 ||| area4)))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join (checked3.join checked4)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 0 &&& exteriorArea = Palette.area ⟨0,0,1⟩ ⟨1,3,1⟩ true 0 := by decide +kernel

end Seven.GateStar.Joint.F274

namespace Seven.GateStar.Bank

theorem r001131145 : AllLabels ⟨0,0,1⟩ ⟨1,3,1⟩ ⟨1,4,5⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs001N.fits Hubs131F.fits Hubs145F.fits Hubs001N.sound Hubs131F.sound Hubs145F.sound true 0 Joint.F274.selected Joint.F274.complete

end Seven.GateStar.Bank
