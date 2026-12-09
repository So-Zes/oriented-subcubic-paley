module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan112

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2236 : Array Nat := (wordBlock 8 60 0xe3e3000000e30000e300000000000000e3e3000000e30000e3e30000e300000000e30000e3000000e3e30000e300000000e30000e3000000 ++
      wordBlock 8 60 0xa90000a9000000000000002f00000000a90000a900000000000000a900a90000000000a900000000000000a900a90000000000a9000000e3000000 ++
      wordBlock 8 8 0x2f000000).toArray
def d2236 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.high 4) (.low 4), .directed (.low 6) (.low 1)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 2 60 0x5010400050105040104050401040 ++
      wordBlock 2 60 0x208000c02080008800800088008040 ++
      wordBlock 2 8 0xc0).toArray.map (fun i => commands[i]!)⟩

def b2236_0 : List Nat := wordBlock 26 60 0xa5ee6ba875574a04e2127d135c9ea9f127a4e51991fdfe605a399791e5a0a2f098205c29d4ccbf73aa919b8291f6cfe4858e074f61bcd916d36455b0fce558985c561cb61580cda55b58b156b0a8552d5495496eb54272195097fc541f17d444d36510b43d402bc74e7abed36f6b047507e51d2fb946d0cc51b359346c960d190ba54626c6518552745ee8051723f141ac58d06a153412cdc500920040223b10077364012cb90015a44000098fed4063fa23f8fa6cce3e94228ee12c839fcd80e7d896 ++
      wordBlock 26 40 0xbe5fc76f8421fbd4df96f40755bbfdf3eede53bbb7939eede4e1bb77e16ed716fbb4a69edd7b2cb5ad9dad676feb4cf9c2d12bdcb2bfc92ca4390b035cb2c0d668b035692c0d4e0b035072c0d358b034a52c06390af2f5b6baaad9adf409ab685b1ada15aeb68566ad9eabab61525ad67882b46d64a90644a9df16aa65a3be98f511
theorem h2236_0 : d2236.checked b2236_0=true := by decide +kernel

def b2236_1 : List Nat := wordBlock 26 29 0x31d0fe3c727d5f16f266c5bc68b16f0dec5bc06b16ef56c5bba4b16edcec583f1b146c99c43581b10d5dcc43576710c069c4022370ff4eec3b0dcb0ca5dcc2a792b067e79c167586fa3e85be8f706fa3cfdbe8f0e6fa3b75be8eac6fa39ed
theorem h2236_1 : d2236.checked b2236_1=true := by decide +kernel

def bad2236 : List Nat := (b2236_0 ++ b2236_1)
theorem ok2236 : d2236.checked bad2236=true :=
  (PointBits.Chart.checked_append _ h2236_0 h2236_1)

def codes2246 : Array Nat := (wordBlock 8 60 0xe3000000e30000000000000000000000e3000000e3000000 ++
      wordBlock 8 4 0x0).toArray
def d2246 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x880088 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2246_0 : List Nat := wordBlock 24 3 0xb8d172abe8f3a16530
theorem h2246_0 : d2246.checked b2246_0=true := by decide +kernel

def bad2246 : List Nat := b2246_0
theorem ok2246 : d2246.checked bad2246=true :=
  h2246_0

def codes2248 : Array Nat := (wordBlock 8 60 0x87000000690000008700000069000000870000006900000087000000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000e3e30000 ++
      wordBlock 8 4 0x69000000).toArray
def d2248 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed (.high 3) (.low 3), .directed (.low 3) (.high 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 2 60 0x80c080c080c0805050505050505050 ++
      wordBlock 2 4 0xc0).toArray.map (fun i => commands[i]!)⟩

def b2248_0 : List Nat := wordBlock 24 60 0xb5d1a8b5d19ab5d18cb5d186b5d16ab5a82eb4f531b4f488b438cab06a7eadc568a9240da8feeba8fdc5a8fbdba8c648a8c643a74f17a6a271a691cda691b1a691a3a69195a6918ba6917da684e9a62395a621b5a2050ca1fa54a1f3d2a1f1e8a19486a19480a04480a043909f4f009ef9ed9ef9df9ef9d19ef9cc9ef9a79ef9949ec1be9ea9ca5d8f625683e8554c9e5455b4544daa47e99f475f5f46ea9d46e54140796a4076bc3ee0303903d738927737b26c ++
      wordBlock 24 12 0xc5d981c438d7be88b9bbb5a5b798cdb7986bb7924bb75f61b72725b7271bb5f600b5d1c4
theorem h2248_0 : d2248.checked b2248_0=true := by decide +kernel

def bad2248 : List Nat := b2248_0
theorem ok2248 : d2248.checked bad2248=true :=
  h2248_0

def codes2254 : Array Nat := (wordBlock 8 60 0xe3e30000e3000000e300cb0000e30000e3000000e300ad00e3000000e3e30000e3e30000e3000000e300cb0000e30000e3000000e300ad00e3000000 ++
      wordBlock 8 60 0xcbcb0000cb000000cbcb0000cb000000cb00000000000000cbcb000000000000cbcb0000cb000000cbcb0000cb000000cb000000e3e30000 ++
      wordBlock 8 8 0xcbcb0000).toArray
def d2254 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 6), .directed (.low 5) (.high 5), .directed (.high 5) (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.run,.mark],[2,14,14,14,14,49,14],(wordBlock 2 60 0x50404c104048405050404c10404840 ++
      wordBlock 2 60 0xf0c0f0c0c000f000f0c0f0c0c050 ++
      wordBlock 2 8 0xf0).toArray.map (fun i => commands[i]!)⟩

def b2254_0 : List Nat := wordBlock 26 60 0xa1b9c0a866c85a19b20a866c22a01cbd28054ee9ea7ef27a8e189ea385e7a8e129ea38327a63f999238ce646e0b981abd2605ae09798ae65e47ed9348d564d222f903829e30bbd28c2e61a26803c7db42e5f6cecf7c2e30d87807c61642fd6c652d5a216cd561ec1535e3c13dfc984dcca112f865247c0e851a2ebe4107114fc49243e56828e7a73232c5e74cb179832bb278caec9b32ab1e4caa9cb32aa714ca6146328ef84ca14e1327b724c9c9173267390c976ff32558b8c932a3324bfa4c92a6e ++
      wordBlock 26 40 0xb7445c2dd116bb743faedcdb71b730296d6a663b5a7bbed69eebb5a7b96d69ee2b5a2772d2d75db49622ec0db38b036caac0db1cb036c3ac0db00b036bcac0dae4ada6a42b5aff4ad67f82b471e0a902a0aa34e2ba8d3896a34d65a8d1d06a32719a65ced698f515a639b5298e6d2a639b3e98e6caa5d211e970c3ba1d380a86f716
theorem h2254_0 : d2254.checked b2254_0=true := by decide +kernel

def b2254_1 : List Nat := wordBlock 26 23 0x316ff24c5bfc5b16ff08c5bfbeb16feecc5bfb7b16fed0c435e67101e6dc40441f0cabc4be91e66fa478bbe91df6fa476fbe91d86fa4753be91d16f412c3bb7e35eed8d1bbb5c93edd80db
theorem h2254_1 : d2254.checked b2254_1=true := by decide +kernel

def bad2254 : List Nat := (b2254_0 ++ b2254_1)
theorem ok2254 : d2254.checked bad2254=true :=
  (PointBits.Chart.checked_append _ h2254_0 h2254_1)

def codes2256 : Array Nat := (wordBlock 8 60 0xe3000000e30000000000000000000000e3000000e300000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2256 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5)]
  ⟨[.tip,.tip,.run,.mark,.run,.mark],[2,14,49,14,49,14],(wordBlock 1 60 0x44004400 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2256_0 : List Nat := wordBlock 22 3 0x367b94d1caaf36f91
theorem h2256_0 : d2256.checked b2256_0=true := by decide +kernel

def bad2256 : List Nat := b2256_0
theorem ok2256 : d2256.checked bad2256=true :=
  h2256_0

def codes2262 : Array Nat := (wordBlock 8 60 0x870000000000000087000000000000008700000000000000870000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d2262 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.run,.mark],[2,14,14,49,49,14],(wordBlock 1 60 0x808080800000000 ++
      wordBlock 1 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2262_0 : List Nat := wordBlock 24 3 0xc27a53bbe52faebae7
theorem h2262_0 : d2262.checked b2262_0=true := by decide +kernel

def bad2262 : List Nat := b2262_0
theorem ok2262 : d2262.checked bad2262=true :=
  h2262_0

def codes2281 : Array Nat := (wordBlock 8 60 0xa100000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0x0 ++
      wordBlock 8 8 0x0).toArray
def d2281 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 1 60 0x400000 ++
      wordBlock 1 60 0x0 ++
      wordBlock 1 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2281_0 : List Nat := wordBlock 23 3 0x179a6267004ec5c948
theorem h2281_0 : d2281.checked b2281_0=true := by decide +kernel

def bad2281 : List Nat := b2281_0
theorem ok2281 : d2281.checked bad2281=true :=
  h2281_0

def codes2282 : Array Nat := (wordBlock 8 60 0xc100000000e3006500e30065c100c100c100c1000000000000000000e3000000e300000000c100c100c100c1000000000000000000c1000000c10000 ++
      wordBlock 8 60 0xc1000000c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000c1000000 ++
      wordBlock 8 8 0xc100c100c100c100).toArray
def d2282 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0x402323444400008080111100001010 ++
      wordBlock 2 60 0x40400000000000000000000040 ++
      wordBlock 2 8 0x4444).toArray.map (fun i => commands[i]!)⟩

def b2282_0 : List Nat := wordBlock 25 60 0x73de8739e9e09cf3978dae1626911a4b3ea5dd7d8466bd00005ab5dfad356b9613664ae4e01571c3aab8b6bd42e49ca0462c4c0ded25d971127c2bc93566049a06a24cd838fca0b67bf8173d55f81da7230ed0e00767c3a3b033d9d7c3bcebcc5266d28430cb4397aa0c8b98bf45a6db62ca653964dc6cb258aa4bdae3209c2410030987a51c83d13581e84490ed9ac476a24a3b465f1790878ba2bf85045be1fd8ff0fe1b987ee2b43d59ba1e97510f464584744a812218e06987e ++
      wordBlock 25 40 0xae31bfd7137ceb8865b5b4529a91df0d1d75ea8a122143bc219fd65ecfe5cc67f18d73f139a9f7f074fbcd225fc6fb2aa6b893dc95c974c8246fd5f225cd89123a6488f21a3ff4fd1e0f9d8a76b2c2924ea1238af0639d6831225418661208f2670463a7822c70be0c501ef3b00f59f707899ec3a3a7e1d1a8d8e8c9a6
theorem h2282_0 : d2282.checked b2282_0=true := by decide +kernel

def b2282_1 : List Nat := wordBlock 26 54 0xc61062b142653c5086ef141f72c4038bf100687c3ee00b0dd580c1f407f03be19c0ee91703b5b3bee21d6fb83ddbdc5c5ef67641bbceddeeb170db9831eed2825eb4a082ac62f40b18b3d2c62925b14e71ec3f81bae78c16b5c954ad70092b1a4f0ac55fbea55d42a957462866b86a01c36a8070946ac4579a6f4a367b0225926a4a61f3741860d265f9da6d7de2d45e6a16177599e5dd104977394c5db69ad6a7deb5a55991612c12581cb8d5cf196
theorem h2282_1 : d2282.checked b2282_1=true := by decide +kernel

def bad2282 : List Nat := (b2282_0 ++ b2282_1)
theorem ok2282 : d2282.checked bad2282=true :=
  (PointBits.Chart.checked_append _ h2282_0 h2282_1)

def codes2284 : Array Nat := (wordBlock 8 60 0xe300690000000000e30069c1e3000000e30000c1e3000000e3000000c1000000c1000000c1000000c1000000000000000000000000000000000000 ++
      wordBlock 8 60 0x8700000000000000870000000000000000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d2284 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x83000083280080280080040040040040000000000000 ++
      wordBlock 3 60 0x100000100000000000000000000000000000 ++
      wordBlock 3 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2284_0 : List Nat := wordBlock 26 42 0xc59c16ef9f53fb0411a98a1950612a7a17fd7385ff07217ddf705ded8617366105a34a8d5f020857b87815d01df56bc94147008451babe140336b4f224a137f3c74bc5ba12ba4774ae66fd27941848de93d0f3bcb43cc41504c72640f571cee422a3b53db8ed2f1c39a76c0d168ee3359264cb5fbd3298b9cc9e1923268d84792a4710f19282939fd
theorem h2284_0 : d2284.checked b2284_0=true := by decide +kernel

def bad2284 : List Nat := b2284_0
theorem ok2284 : d2284.checked bad2284=true :=
  h2284_0

end Seven.GateBits.Sparsebeta1betaPlan112
