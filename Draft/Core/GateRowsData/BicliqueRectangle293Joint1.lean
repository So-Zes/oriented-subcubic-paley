module

public import Draft.Core.GateRowsData.BicliqueRectangle293Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F293

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs12 : List Nat :=
  [0x402700138d5c3c, 0x82c2e7270d407c05, 0x4023b8e2a0ec03, 0x638cc1d460ea03,
   0x5aac755544ea3e, 0x4a637aa469c675, 0x4cef6aab8d543c, 0x804e6675539aa803,
   0x8148a6e8639aa803, 0x84011161c2255c03, 0x4ae246cd54ec03, 0x4bb466d460ea03]

def area12 : Nat := 0xa001240008000000009203fe004000801000000000000000080094011006c1100000000000000000000000000000003f01

theorem checked12 : Covered area12 :=
  Masks.Cover.packed hubs12 (by decide +kernel)

def hubs13 : List Nat :=
  [0x55d00719c15405, 0x801cee6a9400e005, 0x8008c3d8e289c003, 0x452d1aa1cd5405,
   0x422b52d550e203, 0x42f323e465c406]

def area13 : Nat := 0x8001000430000080200005121000000000080005446a280008000000000a00000400040000000040000008000008008000

theorem checked13 : Covered area13 :=
  Masks.Cover.packed hubs13 (by decide +kernel)

end Seven.GateStar.Joint.F293
