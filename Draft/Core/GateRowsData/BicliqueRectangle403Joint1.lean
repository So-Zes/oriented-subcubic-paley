module

public import Draft.Core.GateRowsData.BicliqueRectangle403Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F403

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0x6acaa31a84a027, 0x558e6324d61c60, 0x8600a9e89b2a94a6, 0x4c42e7eb667434,
   0x688d7122a27434, 0x46275518b9cc34, 0x578a9a29921c60, 0x6033d813217c88,
   0x4a22d89b2a94a6, 0x80142d71a1a69016, 0x804f2386c8914e34, 0x4030f29c64c8c1]

def area12 : Nat := 0x514d049d025041500a0094105402946400a4000000000000084300001450410218025a0404000000000000000000050000

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0x4224e37b966827, 0x418d6281d9342c, 0x4446b6b8ee2216, 0x594dd89b080288,
   0x80a04be01c79ba60, 0x4ca879ac400860, 0x8058272032a63860, 0x800d03a6d1c0a027,
   0x80068e1448e1ae2c, 0x4046f6d1c0a027, 0x408d72eb80de16]

def area13 : Nat := 0x13920b842810ca82080980003099535800092dc00000000000000000000002000008000ca0000000082000002080400000

theorem checked13 : Covered area13 :=
  Masks.Cover.packed hubs13 (by decide +kernel)

end Seven.GateStar.Joint.F403
