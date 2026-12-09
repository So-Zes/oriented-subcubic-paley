module

public import Draft.Core.GateRowsData.BicliqueRectangle2435Chart

@[expose] public section

/-! # Independent joint-mask checks on common hub triples -/

namespace Seven.GateStar.Joint.F2435

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def hubs0 : List Nat :=
  [0x196439fcf245990aa1c, 0x199c5e02de632c91c40, 0x1a6455a0963c988560e, 0x19bbdd085f2a8c44807,
   0x17d371468c2a85c1007, 0x1a3c9622cc4b224320e, 0x18736164a0471406608, 0xd2e10f06518c8e20]

def area0 : Nat := 0x24800000000b080000000dc440000000b0820800006cc40001640000b482ba80003744000000000000006310740fcc0bb8

theorem checked0 : Covered area0 :=
  Masks.Cover.packed hubs0 (by decide +kernel)

def hubs1 : List Nat :=
  [0x19845610eb62b0d0017, 0x1a75324ad04b1e4200e, 0x17d3d14a95371b0aa17, 0xd3a12cf591908e1a,
   0x1963f5e48a23090401c, 0x19b3e5aecf662c91447, 0x1a1c2204eb401246009, 0x1a7d1e46d84b1e41c07]

def area1 : Nat := 0x160100013012d000004c0694038068014900000400400000018840000a92000000000011042a480000005c85

theorem checked1 : Covered area1 :=
  Masks.Cover.packed hubs1 (by decide +kernel)

def hubs2 : List Nat :=
  [0x194421d6802b0dc5a0d, 0x19bbd5e4c73c94c5c25, 0xd0240ff67ac88027, 0xcd9f0d34fa388e20,
   0xcde2aeb4ca389e08, 0xcae2eeb4d9b48e10, 0xcce0ade5b99c8e2d, 0x19b3e9826c319544007]

def area2 : Nat := 0x228204000000000000000000042540000000b6800000002102082000000000000000002002000000021022c2

theorem checked2 : Covered area2 :=
  Masks.Cover.packed hubs2 (by decide +kernel)

def hubs3 : List Nat :=
  [0x193be9e4d5419acaa1c, 0x19bc5de4da499b8aa35, 0x1a7b312c79288c04c0e, 0x1a1bd13e973c8c8200e,
   0x1a04ce08eb5fad10010, 0x19848e10eb4a200ca2b, 0x1843ad6494469bc5a19, 0x19033d6463309006e28]

def area3 : Nat := 0x410000000000000025cc000000000000000000000141000000008000001640000000000100000000000a4a20004010884

theorem checked3 : Covered area3 :=
  Masks.Cover.packed hubs3 (by decide +kernel)

def hubs4 : List Nat :=
  [0x196455b6a4349547e33, 0x1a43e9a49b3f1e4cc5f, 0x19b405e4cb62a590c4d, 0x19d3f9a6cf5a2388e28,
   0xd1e7f0867af1002c, 0xcddf4c1359543808, 0xd29dcd04b1e4a20e, 0xcce10cf592388e40]

def area4 : Nat := 0x800fe04000800c0000000000c424000000000002000000000000d1a0000000004012000080280d00

theorem checked4 : Covered area4 :=
  Masks.Cover.packed hubs4 (by decide +kernel)

def hubs5 : List Nat :=
  [0xd01fecf5bac91c40, 0x19b3e984842a8c43207, 0x18bb412e863c9882e0e, 0x199c21d6a44fa00bc35,
   0x1a44de10cf5922cc647, 0x199c55b894471408240, 0x194421d69b41200de61, 0x19f3e9b084321544a07]

def area5 : Nat := 0xfcbc000000210d0400e2b0c800000000000642019000033080000000ae6000000037086420000

theorem checked5 : Covered area5 :=
  Masks.Cover.packed hubs5 (by decide +kernel)

def hubs6 : List Nat :=
  [0x19445212cf4591c5820, 0x1a5455b0c64b1e41c08, 0x19bcb1fcf6791e8a424, 0x1a741e02cf5926d1c47,
   0x199c8e10bf329404a19, 0x19bbd5e4c64fa24f253, 0x19345daa9f3c98cba55, 0x19c4a210eb4011c5a08]

def area6 : Nat := 0x8b60000000041040020000a200308000000000000000000002001000012000480000002003000053000028b3

theorem checked6 : Covered area6 :=
  Masks.Cover.packed hubs6 (by decide +kernel)

def hubs7 : List Nat :=
  [0x195c21faeb379706e1f, 0x199be5bcb247100581a, 0x19ecce10ca5ba005a18, 0x197425d6d84e200f02d,
   0x1a6cf610cf65265002d, 0x17d3c9486b2d0c43207, 0x1a245da6b83d0d81a08, 0x19fc01e89f3293c2610]

def area7 : Nat := 0x10400021320000000004000000001204a00a124000000000000000000000000000000000000000004008000

theorem checked7 : Covered area7 :=
  Masks.Cover.packed hubs7 (by decide +kernel)

end Seven.GateStar.Joint.F2435
