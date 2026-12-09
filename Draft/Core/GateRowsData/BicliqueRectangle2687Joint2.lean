module

public import Draft.Core.GateRowsData.BicliqueRectangle2687Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2687

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x69d446b3154479361446630, 0x6893386bc9947d351388228, 0x6670b843e1e4b9519fccc28, 0x6832475b458ac05d9a8a041,
   0x6671579b517278341808e43, 0x679137dba9ae9b47228d851, 0xcd9a8cf5cacd0478328d06008, 0xd3a6d147db6daa9b288c05812]

def area8 : Nat := 0x140000000000000001000000020000800120000000000000014010002010000000000000

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0xcda2b0d50260d45f298a04e1d, 0xce26724823291c8627900300c, 0xcba471475a38d049240c0260a, 0xcea42f65fa753288288c8340b,
   0xd3a4b166a2c13c90351a03012, 0xcda2ccf6632972983c1849e32, 0xcd65f156db3972581b0c01608, 0xcda6b166eb197494248c02008]

def area9 : Nat := 0x8000000000000000000000000000000000000217044800000000000000000400080020000040000010

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0xd3a28fb75b6d80a2288c0200a, 0xcce48f474359284f258a03008, 0xce6670d82255245f200a03a08, 0xce2671386a74fa632f9145008,
   0xc55bed75ca8cce5f209005808, 0xd1a82c74da190480301404e10, 0xcda48fd6db3d9888378dc4016, 0xd36530d823cd94b1511b86008]

def area10 : Nat := 0x2100600000000000000000000000000201010001000000

theorem checked10 : Covered area10 :=
  Masks.Cover.packed hubs10 (by decide +kernel)

def hubs11 : List Nat :=
  [0xd3266ca51a5d1a7a288a03c1d, 0xd12750d7932936361a0a03a09, 0xd3a4b15753511e79200c0240a, 0xd3a6efd7536d80a7501446012,
   0xd226af86db3d769d30144601d, 0xc4e0ef24d9e8d04e2610c5009, 0xcce2d0d609a8c657208a02e0a, 0xd1a66c751a410268238c0500a]

def area11 : Nat := 0x20100000000000000002041020050000000000000000

theorem checked11 : Covered area11 :=
  Masks.Cover.packed hubs11 (by decide +kernel)

end Seven.GateStar.Joint.F2687
