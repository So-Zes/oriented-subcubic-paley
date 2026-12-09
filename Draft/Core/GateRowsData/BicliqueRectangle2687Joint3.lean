module

public import Draft.Core.GateRowsData.BicliqueRectangle2687Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2687

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0xcaa1b05791f4d457278c0500a, 0xd064f0f7fbcd98b74c944200b, 0xcf657247bb014e6a2b904400f, 0xd3e8f237c3517297411f43c08,
   0xccdf0d6472089e47190a02e0b, 0xc91d0a74d9a09e4a20078300b, 0xcce2d0d77b71aea348220501e, 0xcce45146ea8d2889320b85022]

def area12 : Nat := 0x8000000008400000000000000000009000000000400021000

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0xc59d09e4a1e4da6a308943013, 0xd366d046e324dc51278c0481d, 0xd369124519a8c8471b8683013, 0xd226af867a08f257238c05a28,
   0xccdf0dc6b2c5364e240b05628, 0xd1a6d0e86b3d90be5c228a632, 0xcda2afb6e33d8cb04e244ae48, 0xd124f1384b39768e3d18cbe51]

def area13 : Nat := 0x40000000000000400008000000000000000000000000282004c000000000000

theorem checked13 : Covered area13 :=
  Masks.Cover.packed hubs13 (by decide +kernel)

def hubs14 : List Nat :=
  [0xd322d0979b519897471b0b047, 0xd3a42f26527528813c1449045]

def area14 : Nat := 0x2000000000001

theorem checked14 : Covered area14 :=
  Masks.Cover.packed hubs14 (by decide +kernel)

end Seven.GateStar.Joint.F2687
