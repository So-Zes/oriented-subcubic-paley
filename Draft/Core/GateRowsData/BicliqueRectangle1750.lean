module

public import Draft.Core.GateStarPaletteCover
public import Draft.Core.GateMaskBlocks
public import Draft.Core.GateRowsData.Hubs013NSound
public import Draft.Core.GateRowsData.Hubs121FSound
public import Draft.Core.GateRowsData.Hubs140FSound

@[expose] public section

/-! # Common hub triples for a signed biclique frame -/

namespace Seven.GateStar.Joint.F1750

def table : Masks.Tables := Masks.Tables.stored Hubs013N.chart Hubs140F.chart Hubs121F.chart
abbrev Covered := Masks.Cover ⟨2,196,9604⟩ table

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0xd5643005d220fa4d, 0xd5222fb79b6d441e, 0xd322274300c41a01, 0xd1dfed5481305214,
   0xd162aa2260e0580b, 0xbd9a281339604a21, 0xd322ec2240d41e04, 0xcd55ead45974340b,
   0x1a2c617660240b4580f, 0xca55a9a2f8941e03, 0xc7a22db4c0ac1605, 0xc0dd0b53a8f02e0b]

def area0 : Nat := 0x1024009102414100005013cec409010090b122439b4434000002000280201ca0000188020209a0208080022018a000029a

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0xc62291068a610243, 0x1a1cb5fcc13895c580f, 0x67af470240b20f, 0x6630b79abce629,
   0xbc592a2371206e0b, 0xcd1a8a94c9809026, 0xc4534913b1683c16, 0xd4235154f1d89026,
   0xd2a350379a943c0a, 0x1a6445e665318b01a08, 0x6a8c9441f8900f, 0x6950357244da1e]

def area1 : Nat := 0x8082000e00a84088021486082242c0000400000108c00016800820200000022800215a4000000048800000001284000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x6531e4e1f8be0f, 0xc71d0aa409206c14, 0xcb60ce2480f8481e, 0xcf615065e2404c0f,
   0xd0246e85ead43c1b, 0xd5297026ba4d0244, 0xd5643126f95c2813, 0xcd1d4e54d1f0580b,
   0xb9d4e9c331803e02, 0xce5a2ad3f1c45a27, 0xcb9a4ba429f0ba4d, 0xcf246ea578c03613]

def area2 : Nat := 0x20000000004849004000100210d121040000000000200426048030d0c2000014800000000000000012012d00010c20001

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x1a246530571d0ac420b, 0x171a41166e240f81e0a, 0x174379aa903a8f83c14, 0x17438cea5e29920420b,
   0x1a5b9d94813b198b644, 0x6a9267dba09213, 0x699123b16c900b, 0x620e54e2410a0f,
   0x670e86cb08761e, 0x624d74ca40ae1e, 0x662e86ca98bc1e, 0xd127921692b8c057]

def area3 : Nat := 0x400500063c00002400c405a00000000000000044100001000040090020c00000040010000011000c000001400000001b4

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0xd4a32e865240880a, 0xcb6169c2f95c5821, 0xd12049b489c04e0f, 0xd159aa9329105e01,
   0xc9a330e68a990250, 0xcf270f3572201a0a, 0xc6d749c3e980421f, 0xd4a00c158a14f80f,
   0xd2a631c78b65441e, 0xc999a81389104c19, 0xcd642e860a2c7c1f, 0xc9618e85aa283613]

def area4 : Nat := 0x40008024419000000000240c4308c000000201c200810000002100000492010810400000d70000082021c000

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xd2a7d06481844c0d, 0xce242ea57a14e63e, 0xc39a2be552310244, 0xcf20af16ca24d24d,
   0xc85b4d2599a4b65a, 0xcf60ce64815c5c14, 0xd268ec137120420f, 0xd1dd4c1459d4900f,
   0xc79b6be569f87e0b, 0xc11e6b54e15c9e0b, 0xb55a6af451849e0b, 0xba182a63b0f85a21]

def area5 : Nat := 0x2000000000000000000000000862484430100010900000020000000163000024880000000421

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x197c81a45b2d0a4421f, 0x18f469cea74e180421f, 0x1833a16a9c30884280b, 0x1a2c39e29842988a63a]

def area6 : Nat := 0x30000000000040000000000000410000000000004000000000

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def exteriorArea : Nat := ((area0 ||| (area1 ||| area2)) ||| ((area3 ||| area4) ||| (area5 ||| area6)))

theorem complete : Covered exteriorArea :=
  ((checked0.join (checked1.join checked2)).join ((checked3.join checked4).join (checked5.join checked6)))

set_option maxRecDepth 30000 in
theorem selected : Palette.area ⟨0,1,3⟩ ⟨1,4,0⟩ true 1 &&& exteriorArea = Palette.area ⟨0,1,3⟩ ⟨1,4,0⟩ true 1 := by decide +kernel

end Seven.GateStar.Joint.F1750

namespace Seven.GateStar.Bank

theorem r013140121 : AllLabels ⟨0,1,3⟩ ⟨1,4,0⟩ ⟨1,2,1⟩ :=
  Palette.labels (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel) (by unfold Palette.signed; decide +kernel)
    Hubs013N.fits Hubs140F.fits Hubs121F.fits Hubs013N.sound Hubs140F.sound Hubs121F.sound true 1 Joint.F1750.selected Joint.F1750.complete

end Seven.GateStar.Bank
