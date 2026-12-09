module

public import Draft.Core.GateRowsData.BicliqueRectangle2676Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2676

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x69f166b335809d3c9b48032, 0x34fa04593c79200cc5a14, 0x686fe7db59a2c25c9e4560b, 0x674cf5ba652880319285a1a,
   0x67b2b944599ec6469005a29, 0x646f97c3a53a80200d4521a, 0x3417b27d1c892f1382411, 0x337923adb495459ac441d]

def area0 : Nat := 0x90000005000000000000000000000001780012848000000000000000000000201158801600109

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x3176b2f972893211c3c0c, 0x34c95421b6cf470c8440b, 0x30975ad53a79370c85e11, 0x34897c3dd68d228cc3e17,
   0x3486bae91e793c0cc560a, 0x344a0c8d2878359488a26, 0x691207bb597260238301609, 0x6993267a551a7b220883a09]

def area1 : Nat := 0x2000000000000000000000000000000000000704202810000000000000000101a008840000000400000000

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x67333792dcfe64260883a0a, 0x670ea58a651c6325874240a, 0x666f675b7d80b0279282609, 0x69b35753156a792f8b4240c,
   0x6993d92441ac9c439a03a12, 0x6550f77b450243200b84a0a, 0x5ecd160200fe56220903214, 0x69ecf66a55027b220ac4217]

def area2 : Nat := 0x194000288400000000000000044000000000c05008800000

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x69f2b8b278f240198b4280b, 0x66b0f7c3c93a80330a4420f, 0x6751367b1580992a878340a, 0x651247fb611e7f2a93c320b,
   0x5f2ed66ae54e7936948560f, 0x68f417934d286c2590c4a1e, 0x6994880ae944791a0ac360b, 0x673127db3d8055278882e0b]

def area3 : Nat := 0x1200900002a205600c880

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

end Seven.GateStar.Joint.F2676
