module

public import Draft.Core.GateRowsData.BicliqueRectangle1309Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F1309

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x33092b9dbea33b958401c, 0x34e85265187d288481c09, 0x3306f2d924872e9402810, 0x34593c09e2a34892c4008,
   0x341843717a922b0b04208, 0x349923b1647b3089c200a, 0x333853bd728a248802c14, 0x32685bd1ce9b411682009]

def area8 : Nat := 0x40000000000000000000280000000000048000000280010000000000000000000002c580000000010000000014c0000

theorem checked8 : Covered area8 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x316742f52e8c3090c1a0a, 0x33391c25e8b6248a03e0c, 0x32a883d1a48c411641207, 0x34292bf5de7b2d1583810,
   0x3357ab3588923d1283a0a, 0x32b87bf5cec84f1e4861d, 0x33680bd5d0c54aa488c1d, 0x33b82ba176b5488782808]

def area9 : Nat := 0x1002c00000000000000030800000000004010000000000000000000000000000000004e00004010000

theorem checked9 : Covered area9 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs9 (by decide +kernel)

def hubs10 : List Nat :=
  [0x341903c56ea32b084280b, 0x331903b95e8a3d964ac0d]

def area10 : Nat := 0x2080804000000000000000000000000

theorem checked10 : Covered area10 :=
  Masks.Cover.product Masks.Widths.grid28x14 hubs10 (by decide +kernel)

end Seven.GateStar.Joint.F1309
