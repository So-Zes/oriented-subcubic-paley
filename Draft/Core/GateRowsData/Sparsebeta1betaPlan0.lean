module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan0

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes44 : Array Nat := (wordBlock 7 60 0x470000047000004700000470000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d44 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x11110000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b44_0 : List Nat := wordBlock 22 6 0x86da1a1b4fe436dd10dab023cf9c8f0d7
theorem h44_0 : d44.checked b44_0=true := by decide +kernel

def bad44 : List Nat := b44_0
theorem ok44 : d44.checked bad44=true :=
  h44_0

def codes50 : Array Nat := (wordBlock 7 60 0x32e500032e50000000000000000032e500032e500023800002380000000000000000002380000238000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d50 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 2 60 0xa0a00000a0a0404000004040000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b50_0 : List Nat := wordBlock 24 12 0x84fefa84866781eb2678a1837863dc7342d0722bc372164d6beea5048b9202caa601e8d9
theorem h50_0 : d50.checked b50_0=true := by decide +kernel

def bad50 : List Nat := b50_0
theorem ok50 : d50.checked bad50=true :=
  h50_0

def codes70 : Array Nat := (wordBlock 7 60 0xd2000000000000d20000000000000000000000000000000000000000d2000000000000d2000000000000 ++
      wordBlock 7 4 0x0).toArray
def d70 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.run],[2,14,14,49,14,49],(wordBlock 1 60 0x808000008080 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b70_0 : List Nat := wordBlock 24 6 0xb7726db74ce9a8eaaaa8d7e8a1def6a1a6b0
theorem h70_0 : d70.checked b70_0=true := by decide +kernel

def bad70 : List Nat := b70_0
theorem ok70 : d70.checked bad70=true :=
  h70_0

def codes76 : Array Nat := (wordBlock 8 60 0x8b00a9000000a90000000000000000008b00a9000000a90000000000000000008b00a9000000a90000000000000000008b00a9000000a90000000000 ++
      wordBlock 8 4 0x0).toArray
def d76 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 4) (.low 4), .directed (.low 4) (.high 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.run],[2,14,14,14,49,49],(wordBlock 2 60 0x840400008404000084040000840400 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b76_0 : List Nat := wordBlock 24 12 0x99211498172b9792e28502ce8502cb8395197690d67690d4742f586f57d86f57d76c7c74
theorem h76_0 : d76.checked b76_0=true := by decide +kernel

def bad76 : List Nat := b76_0
theorem ok76 : d76.checked bad76=true :=
  h76_0

def codes98 : Array Nat := (wordBlock 7 60 0x11c000011c000011c000011c00000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 7 4 0x0).toArray
def d98 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 1 60 0x444400000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b98_0 : List Nat := wordBlock 22 3 0x36865cd3ac7f39a2f
theorem h98_0 : d98.checked b98_0=true := by decide +kernel

def bad98 : List Nat := b98_0
theorem ok98 : d98.checked bad98=true :=
  h98_0

def codes104 : Array Nat := (wordBlock 8 60 0xe1000000e10000000000000000000000e1000000e10000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d104 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x11001100 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b104_0 : List Nat := wordBlock 22 3 0x321b32a654359a531
theorem h104_0 : d104.checked b104_0=true := by decide +kernel

def bad104 : List Nat := b104_0
theorem ok104 : d104.checked bad104=true :=
  h104_0

def codes116 : Array Nat := (wordBlock 8 60 0x65000f0065000f0065000f000f000f000f000f000f000f000f000f000000e1000000e1000000e1000000e1000000e1000000e1000000e1000000e1 ++
      wordBlock 8 4 0x65000f).toArray
def d116 : Chart :=
  let commands : Array Action := #[.directed .zero (.low 5), .empty, .directed (.low 5) .zero, .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x767676666666665454545454545454 ++
      wordBlock 2 4 0x76).toArray.map (fun i => commands[i]!)⟩

def b116_0 : List Nat := wordBlock 23 60 0x6d0cb8d3ac7d9cd17ae51c257da30a97cfd234e5a30b5a458e2a8701fd091d39fb3473f66827c906cf56529da6093a70d074b3b0e96749d2bb93a5540744f4ce71541cbd24368c6e5a3d44a7ec792f057241266438c88849040fdc861fb9063e9ec87911b8f1b531e33963c671878cc80ef7571dabce3a2878730a38c9ecf18375a306ea0601f88b150c141ce0241f64467b488272f10265a2043ec4081b8810311002701f78143bdd78730a7 ++
      wordBlock 23 12 0xbc7cbb5ba0e27fd37cfe4ff9f9fab2105460c69541321c824ec8e903fdd1dd1b9eb69
theorem h116_0 : d116.checked b116_0=true := by decide +kernel

def bad116 : List Nat := b116_0
theorem ok116 : d116.checked bad116=true :=
  h116_0

def codes121 : Array Nat := (wordBlock 4 60 0x0 ++
      wordBlock 4 60 0xd0d00000000000000000000000000000000000000000d0d0000 ++
      wordBlock 4 8 0x0).toArray
def d121 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 6) .zero]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 1 60 0x0 ++
      wordBlock 1 60 0x5000000000050 ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b121_0 : List Nat := wordBlock 23 12 0xdc9c2f965ee6fa6a3d3e050a1901d1d402dc14b732ade15c200eae6354f23d59959a2
theorem h121_0 : d121.checked b121_0=true := by decide +kernel

def bad121 : List Nat := b121_0
theorem ok121 : d121.checked bad121=true :=
  h121_0

def codes122 : Array Nat := (wordBlock 8 60 0x6500e100e100e100e100e100e100e100e100e100e100e100e1000000e1000000e1000000e1000000e100000000000000000000000000000000 ++
      wordBlock 8 60 0x47000000470000e10f0000e10f00650065006500650000e10f0000e10f006500000065000000000047000000470065000f0065000f00000065 ++
      wordBlock 8 8 0xf0000000f).toArray
def d122 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 6), .directed (.high 2) (.low 2), .directed (.low 6) .zero, .directed (.low 2) (.high 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 3 60 0x2041041041041041041001001001001000000000000 ++
      wordBlock 3 60 0x400400b00b08208200b00b080080004004083083002 ++
      wordBlock 3 8 0x3003).toArray.map (fun i => commands[i]!)⟩

def b122_0 : List Nat := wordBlock 24 60 0x922dc58db7aa85f6dc8540a9844bac844960844802839ea4839e9f839c9e7aef697764f17764ee7764eb7764e871474b6f84d26bac836ba7eb6b6a626a40e2674ff26335825f1b125b00a256e6324c22274a37694a37674a37644a375f4936fb44b03e445b474457734456f54323a041f78b41f78541f40b35560728698825699f25699e25699a256999246805227e0b2279732276b721ba022123fb2123f8211fef038e490386a102f6a602f20e01ccb501c385 ++
      wordBlock 24 40 0xe7a133dbbf77db1eb0d9c7b0d9b48cd9921bd99218d4bfe8d23cc5d19145d18a61d150fad150f5d11a99cfd90bcd7613cd55f1cd55ebcd4fcbc665a1c24b31c1b54abe30c1ba4f22ba4b4eba1651b5fbe1b3a87fb1e171adc701aaf2ffaaeb57aacc65a6b1f5a297859e7d159d51479a62a599d093964835
theorem h122_0 : d122.checked b122_0=true := by decide +kernel

def b122_1 : List Nat := wordBlock 26 23 0x25b16f2969f58a5954c28e883ce398ae38e172f5f881467dfbd09f6c3225dd095d7739f857180255c4f4b557e50d3fa6354fbc091225a25488d9410faa12418ca35045b073f3259ce8c2a8
theorem h122_1 : d122.checked b122_1=true := by decide +kernel

def bad122 : List Nat := (b122_0 ++ b122_1)
theorem ok122 : d122.checked bad122=true :=
  (PointBits.Chart.checked_append _ h122_0 h122_1)

end Seven.GateBits.Sparsebeta1betaPlan0
