module

public import Draft.Core.GateRowsData.BicliqueRectangle2457Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2457

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs8 : List Nat :=
  [0x1a551e18c146a106830, 0x1a4d21fec95ea9d0417, 0x3328a36178a44da28c62c, 0x33897c8216b53691c6c25,
   0x34e9b429827f2d8d04807, 0x34e9b3e5b6a4361482c08, 0x34ba1c2194c63693c5216, 0x3479bc39f8a7460cc4c0c]

def area8 : Nat := 0x10c049000008480000850a040010210002892a8000000000086a800000001200000000800400000000008008008

theorem checked8 : Covered area8 :=
  Masks.Cover.packed hubs8 (by decide +kernel)

def hubs9 : List Nat :=
  [0x3478bbfdcebe509983611, 0x30a7f29d12521a0bc4c07, 0x33d9841986a3379485a27, 0x328833d18c7b2909c2e0d,
   0x34b9bb194a6f290b44e20, 0x3407f3d9b06d2f0b05020, 0x34785ba54e6a2d0d05c2b]

def area9 : Nat := 0x184048010c000000000001a400000040000000000000004000000000000000024800000000400000000000000001d0

theorem checked9 : Covered area9 :=
  Masks.Cover.packed hubs9 (by decide +kernel)

end Seven.GateStar.Joint.F2457
