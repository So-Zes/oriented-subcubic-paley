module

public import Draft.Core.GateRowsData.BicliqueRectangle1618Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F1618

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0x1a0485d0b5459444a0a, 0x199489bcba351203214, 0x19e419a8bc481785621, 0x19ecca40ed5b9ec421e,
   0x19a4094a9a4815c4220, 0x1a3cc614bd5a1582810, 0x1983a16276291283408, 0x198c25ca8d361205a10,
   0x1823a5b0b4480ec5220, 0x1a5419dab1480f84208, 0x198c31d0b53a92c200a, 0x199411c6c1479204014]

def area12 : Nat := 0x2000000000000000000000088000000000000000041000000200ca00000000000000000000000000000000000000000000000b80000000000000000000000390000000000000000000000000

theorem checked12 : Covered area12 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0x1a4bccf66c299443209, 0x1a1bf9b0ba3007c3216]

def area13 : Nat := 0x200000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000c01

theorem checked13 : Covered area13 :=
  Masks.Cover.product Masks.Widths.grid98x14 hubs13 (by decide +kernel)

end Seven.GateStar.Joint.F1618
