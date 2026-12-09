module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateRowsData.BicliqueStripWidths
public import Draft.Core.GateRowsData.Hubs014NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs304FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1990

def table : Masks.Tables := Masks.Tables.stored Hubs014N.chart Hubs304F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨28,14,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x666b14897caa0e, 0x648dd5c9603815, 0x5f4eb4ca38980e, 0x333842c90e47,
   0x602db4b2009023, 0x65b0f601a4aa0e, 0x620fa67970440e, 0x65714759f41c0d,
   0x66304589f4ae2e, 0x6490375120380d, 0xc559ac8471541e0d, 0x654cf47190801c]

def area0 : Nat := 0x377f0000b6f12400000da40002d9c2411fe42468924000000043c0002b5e63dd0814204000ef7c8f6fbfe67d

theorem checked0 : Covered area0 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x648dd5e21cb01c, 0x6591375a90fa0c, 0x5fac847220aa13, 0x5d6df519e4641f,
   0x626d14b100380b, 0x34180bc9726b, 0x69f0f792bc9a07, 0x61ef243968aa0e,
   0x5f0eb501e4880a, 0xce5f6ce401609234, 0xb25408e3291c6813, 0x333843ad645c]

def area1 : Nat := 0x20800000000095e4bc820000282206f5824e4bd1390000000000056b00005b70f7c000071c7ff14c05300b7856b

theorem checked1 : Covered area1 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x69f0369300f21c, 0x616eb4b200640e, 0x698f8659e0881e, 0x6590f75990580e,
   0x672f24ca048e14, 0xd29629026090260d, 0x33387bad640e, 0x3338b2dd1c0e,
   0x32c793010e1c, 0x6732b75a751c0e, 0x610dd5f9545407, 0x6630479ac4fa24]

def area2 : Nat := 0xe19c0000000000000356e090400095a8000d59eb6b000284000018610002cb80000000120448112064301205ce10dafcf1

theorem checked2 : Covered area2 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x656d1611f8b00f, 0x6630479ac4ae17, 0x6832378290da1c, 0x65900451005c1e,
   0x67f0861ad10c07, 0x658e947168801c, 0x5d4984a248940b, 0x666ba471541c0b]

def area3 : Nat := 0x1ece00000000000280000000000000001a20688000000000016510001010820608182062c182040000000000

theorem checked3 : Covered area3 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs3 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| area1) ||| (area2 ||| area3))

theorem complete : Covered exteriorArea :=
  ((checked0.join checked1).join (checked2.join checked3))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 &&& exteriorArea = Palette.area ⟨0,1,4⟩ ⟨3,0,4⟩ false 2 := by decide +kernel

end Seven.GateStar.Joint.F1990

namespace Seven.GateStar.Bank

theorem r014304121 : AllLabels ⟨0,1,4⟩ ⟨3,0,4⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs014N.fits Hubs304F.fits Hubs121F.fits Hubs014N.sound Hubs304F.sound Hubs121F.sound false 2 Joint.F1990.selected Joint.F1990.complete

end Seven.GateStar.Bank
