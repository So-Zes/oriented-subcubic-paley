module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan1

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes124 : Array Nat := (wordBlock 8 60 0xe100000069000000e1000000000000000000000000000000000000000000e100000000000000e1000000000000000000000000000000000000 ++
      wordBlock 8 60 0x6900000000006900000087000f006900000087000f0000e10f000000000000e10f0000000000000000000f008700000000000f008700000069 ++
      wordBlock 8 8 0x6900000000).toArray
def d124 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3), .directed (.low 6) .zero]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x1002001000000000000000040000040000000000000 ++
      wordBlock 3 60 0x20000800c40800c400c00000c000000103000103002 ++
      wordBlock 3 8 0x2000).toArray.map (fun i => commands[i]!)⟩

def b124_0 : List Nat := wordBlock 26 60 0x49a6f212650c049816e125bab0495bea11a4d66436c928f9026b3cef89ccb10b432aba5cca3b232f9571cb3fa4e2c254a4ae88de2b7cb38a326db27348bc98151d24ff21c90c32f226ee5089b0dc22642d0897b4421028048409ff21027f08409f71f789507b5bff1d4afa06e90ea188c8fc5e986f161cb285825bf14227bc5089ee14227a85089e9130bbac4c0ec312fe54c4bee9b1191f4441e9c30f6c2c430a2410c288f830a23b0c288e02d5ddb0b54c8c2d486b0b4a10c2452eb083de4c1f008e ++
      wordBlock 26 30 0x96a594a5a762a96982ea5a56028ebb26e3ae1e38eb06ee3aac4b7f68409fd964a7f62e49fd6b6a60e469d83469f60bee5d82b08f609961d821a7f6073ddd64dff159253a56449e158ffb6563b3d158da325631dc1532fd3d43f83349cc76126e6d0
theorem h124_0 : d124.checked b124_0=true := by decide +kernel

def bad124 : List Nat := b124_0
theorem ok124 : d124.checked bad124=true :=
  h124_0

def codes130 : Array Nat := (wordBlock 8 60 0xe10000a9e1000000e1000000e1000000e10000a9e1000000e10000000000e1000000000000000000000000000000e100000000000000000000 ++
      wordBlock 8 60 0xa900000000000000a900a90000000000a90000000000a90000000f00a900a900a90000000f00a90000000f00a900a900a90000000f000000e1 ++
      wordBlock 8 8 0xa900a90000).toArray
def d130 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 4) (.low 4), .directed (.low 6) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 2 60 0x10901010109010010000000100000 ++
      wordBlock 2 60 0x20002200200203222032032220301 ++
      wordBlock 2 8 0x220).toArray.map (fun i => commands[i]!)⟩

def b130_0 : List Nat := wordBlock 25 60 0x58adbaac558654fdf96a7098f538465a9c23154284bea0e1bf4dcd88a6dd4253576329ab9f94d5cbaa6ae28d32c2ca98b0894c5596a6297453140ea989b194c4adea62418515d76688fd154304cda18251d0c11926a0c033492cd19f7a54ce30ae6716cf338b651792f68bb23525cd8cc2e6bfd1735854b9a9645a2a422c66f31632228b1865c58bdd22c5c3b162cc68b15b7c53f753269527128d894946b324a32dd1cb0d80cdeab866f40c33790a176e8086ac4b031464214870b ++
      wordBlock 25 40 0x8b3608c4cb922208a710c224e861025c283fca141f910a0ce585065dc01c2e5ff6a4aff44997f7cc8bf450a5eedf0ef1543d78a9fbbc54acde2a4daed3057758f1fbac7195891ddcc3ee43601a092ff4ed97fa14cbfd0a35d4509ae87119735774b9ab715cd4e6ae6a3ed6483d2b1764158b872ac5ae2562cc5ab160d1
theorem h130_0 : d130.checked b130_0=true := by decide +kernel

def b130_1 : List Nat := wordBlock 26 29 0x21a366f8609e81e4879577146d5c9b0287165f998ce9775f627b169f3f959b8975584d5b5609f5d5791c755db10d543ffc53b2aad4a04135280efd4a034e5280be947f1ef4fea0393fa7214c901712b113346398a118759c4601441179484
theorem h130_1 : d130.checked b130_1=true := by decide +kernel

def bad130 : List Nat := (b130_0 ++ b130_1)
theorem ok130 : d130.checked bad130=true :=
  (PointBits.Chart.checked_append _ h130_0 h130_1)

def codes132 : Array Nat := (wordBlock 7 60 0x19406501940650194065019406500000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d132 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x555500000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b132_0 : List Nat := wordBlock 23 6 0x27c139c1796c74eed27626407ad6f87c2e3
theorem h132_0 : d132.checked b132_0=true := by decide +kernel

def bad132 : List Nat := b132_0
theorem ok132 : d132.checked bad132=true :=
  h132_0

def codes140 : Array Nat := (wordBlock 7 60 0x6500000000000000000006500000650000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x65).toArray
def d140 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x100110000000000 ++
      wordBlock 1 4 0x1).toArray.map (fun i => commands[i]!)⟩

def b140_0 : List Nat := wordBlock 21 3 0x7cabc5f4068bfedb
theorem h140_0 : d140.checked b140_0=true := by decide +kernel

def bad140 : List Nat := b140_0
theorem ok140 : d140.checked bad140=true :=
  h140_0

def codes142 : Array Nat := (wordBlock 8 60 0xe1e1000000000000e1e1000000000000e1e100000000000000e100e10000000000e100e10000000000e100e10000000000e100e100000000 ++
      wordBlock 8 4 0xe1e10000).toArray
def d142 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0xc0c0c050505050 ++
      wordBlock 1 4 0xc).toArray.map (fun i => commands[i]!)⟩

def b142_0 : List Nat := wordBlock 24 12 0xb91e7aab95c2a5130d3925f13925e738c69038c68a3781d23781cd2328fc1576d90cc9ff
theorem h142_0 : d142.checked b142_0=true := by decide +kernel

def bad142 : List Nat := b142_0
theorem ok142 : d142.checked bad142=true :=
  h142_0

def codes148 : Array Nat := (wordBlock 8 60 0xe100000000000000e1000000000000000000000000000000000000000000e100e100000000000000e1000000000000000000000000000000000000 ++
      wordBlock 8 60 0xcb000000ad000f0000000000cb00000000000000000000000000000000000000cb000000ad000f0000000000e1 ++
      wordBlock 8 8 0xcb00000000).toArray
def d148 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.low 6) .zero, .directed (.low 5) (.high 5), .directed (.high 5) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 3 60 0x40000040000000000000001040000040000000000000 ++
      wordBlock 3 60 0x4003080004000000000000004003080001 ++
      wordBlock 3 8 0x4000).toArray.map (fun i => commands[i]!)⟩

def b148_0 : List Nat := wordBlock 25 48 0xc1096be0849d70424278211b1c108a7e0843b70421176394cfb1ca36d8e502ec72753639347b1c972d8e4a0e8fe96725927e92c90e49646ea4b22b12590f692c84a49640ca208fe2ed3894650a6db27b7119339c2c6caf3624df230f359574a1fea5ad0350a64ca83225d362c0a85ffa73c2f9e9cfe5fce5a4046a13d5348f46176dae8946f5a3cbda81d457d0cde7a84d2a861dca29
theorem h148_0 : d148.checked b148_0=true := by decide +kernel

def bad148 : List Nat := b148_0
theorem ok148 : d148.checked bad148=true :=
  h148_0

def codes150 : Array Nat := (wordBlock 7 60 0x470000047000000000000000000047000004700000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d150 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x11001100000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b150_0 : List Nat := wordBlock 19 6 0x38bb1ea6d7c194379c75f0d33969e
theorem h150_0 : d150.checked b150_0=true := by decide +kernel

def bad150 : List Nat := b150_0
theorem ok150 : d150.checked bad150=true :=
  h150_0

def codes154 : Array Nat := (wordBlock 8 60 0xe187000000000000e187000000000000e1870000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0xe1870000).toArray
def d154 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x9000900090000000000000000000 ++
      wordBlock 2 4 0x90).toArray.map (fun i => commands[i]!)⟩

def b154_0 : List Nat := wordBlock 24 6 0xb81d75ab1662a2fe3a382501374b3c36d4cb
theorem h154_0 : d154.checked b154_0=true := by decide +kernel

def bad154 : List Nat := b154_0
theorem ok154 : d154.checked bad154=true :=
  h154_0

def codes156 : Array Nat := (wordBlock 8 60 0x870087e10fe10f00870087e10fe10f00870087e10fe10f0087008700e10000000000e100e10000000000e100e10000000000e100e10000000000e1 ++
      wordBlock 8 4 0xe10fe10f).toArray
def d156 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.high 3) (.low 3), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x663366336633664554455445544554 ++
      wordBlock 2 4 0x33).toArray.map (fun i => commands[i]!)⟩

def b156_0 : List Nat := wordBlock 24 60 0x9ab2009a93c39a7b409475748e857685515e8524f67e8d5d76c1b576a3776fbcaa6f612c641b4c641b3e5c80335c801755114e550c0e54ea5154c2ab51efce4d47b54d477d45b92b45b68b45a5da459b684430753e0b7b3dd3793dc8f93dbc913b3a5d30dec830db5730235030108e2ffdcc2fd8482e8e8f2e81102a0b2329d2dd29c01b29ad592835f92831c526bc1d268dfb2067171a85d01a7e2b1a206f1a0dad19faeb19d567178a7a17408f124bb00af2c7 ++
      wordBlock 24 6 0xc8d486c88da6c1588fc0dd2fb1dd4cb1798c
theorem h156_0 : d156.checked b156_0=true := by decide +kernel

def bad156 : List Nat := b156_0
theorem ok156 : d156.checked bad156=true :=
  h156_0

end Seven.GateBits.Sparsebeta1betaPlan1
