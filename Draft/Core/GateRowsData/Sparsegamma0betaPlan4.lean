module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsegamma0betaPlan4

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes1090 : Array Nat := (wordBlock 8 60 0xa10b0000a10b0000a10b0000a10ba10ba10b0000a10b0000a10ba10b00000000a1000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xa10b0000 ++
      wordBlock 8 8 0x0).toArray
def d1090 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x606060666060660040000000000000 ++
      wordBlock 2 60 0x60 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1090_0 : List Nat := wordBlock 23 60 0xb066fd60beaabfd0956cdf2aa17854b116a941a3527f72a4f2a5498f8a92fa552592aa4877548fc8a9128d522146a43df54875ca7c02d4dd2129b965d3701da6cacb4d91c29b1eed3637ba6c56f46d70a87e55d0f9cca1e38543a6e2870efd0e1aea1c1d54382e67c1834f7de5def53d3c5baf77ea2eefc50ddf77bbbed6f761e9ceb7319d6e013ad8f275b05cea3a79d29113a4fd6749b14e92cf9a2c49aad8ca50acdc70e6d8c371d8e6a0e ++
      wordBlock 23 40 0xd576bda84f2f4f723e9e9afd3cbb7a7945f4ed2fe9af7fd352bfa6931f48cb7e62b1fc9ce878c076f17ea1e2da0bc59ea78b1eaf157f7e2ab57c54f078a9aff15239e299bbc52427848d5eee363ddb3a3bb3c6775f82eea439dd4627ba87b775063ec3923586ceab0d22d619b2ac32a1584fd2
theorem h1090_0 : d1090.checked b1090_0=true := by decide +kernel

def b1090_1 : List Nat := wordBlock 24 60 0xbec021bebb89beb879beb4a5beb0d1be947dbc6b0eb9a9eab9a616b9a48eb99e6eb99ce6b98776b97cbeb9707eb9674eb8166eb800feb7fc66b7d55ab7d186b7cb66b7c3beb7c236b7bc16b7ba8eb7ab3eb795ceb79136b68e6eb6176ea586d99e66859bd1a18c5b76898e12827c2d72c7aa72bc2e72ac1a72a9ce72a78272a5367289a672875a726732700ef26c8a926c10d66b43a66b3bfe6b2fbe6b04de6afbae6aef6e6accfa6acaae6ac8626ac6166ac48e ++
      wordBlock 24 40 0xd0ccd5d0c21dd0ba75d03911cef535ce3dadcb520dcb3149c876e1c7f88dc7f3f5c7f021c7ef5dc7d4b9c7c195c7ac25c78bfdc75665c75419c751cdc74f81c3ff09c29731c2871dc284d1c28039c27d29c25249c23cd9c219a1c211f9c07aa9bfb5e5bf8253bef4f5bef121bee8b5bee669bed4cdbec26d
theorem h1090_1 : d1090.checked b1090_1=true := by decide +kernel

def b1090_2 : List Nat := wordBlock 24 49 0xe59b3ee59219dfe11ddf7529df7155df6f09df6d81debbd6de9c72de90f6de50a6de3142de307ede2d6ede2caadce7eddcd04ed9582ed91656d9140ad911bed90f72d71f35d712f5d7083dd6d2a5d693ddd69255d69009d68c35d421bdd3fcfdd3fc39d3f3cdd3f309d3e851d3bd71d3bcadd3b2b9d32761d142bdd13b15d12a3dd125a5d1026dd0d915d0d851d0cfe5d0cf21
theorem h1090_2 : d1090.checked b1090_2=true := by decide +kernel

def bad1090 : List Nat := (b1090_0 ++ (b1090_1 ++ b1090_2))
theorem ok1090 : d1090.checked bad1090=true :=
  (PointBits.Chart.checked_append _ h1090_0 (PointBits.Chart.checked_append _ h1090_1 h1090_2))

def codes1092 : Array Nat := (wordBlock 8 60 0xa10b0000a10ba10b0000000000000000a10b0000a10ba10b0000000000000000000000000000000000000000000000000000000000000000 ++
      wordBlock 8 60 0xb0000000b0000000000000000000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000a10b ++
      wordBlock 8 8 0x0).toArray
def d1092 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 5) .zero, .directed .zero (.low 5)]
  ⟨[.tip,.mark,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x9099000090990000000000000000 ++
      wordBlock 2 60 0x101000000010000000000000000009 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b1092_0 : List Nat := wordBlock 24 60 0x5cadcb5cac435c187f5c163358b5cf57938055d15055cd7c523e87507f4e507b7a4ebd1e4eb94a4e2a1e4d8c664cfaee4cf71a4b39824b38be4b35ae4b34ea4834ee4830564708ce47043645de3645469e454206438222425b5e42584e4256c64253b639a78f398fba39867a3217e6318732317f8a2a6ce629462229418a28d03a235bd3222d4e2108ef20ffbf1b1c3b18c95718c02716c5ea11ae1e11198610875a1082c20fa8a70a9d0b08d9ee08493a084192 ++
      wordBlock 24 40 0xa750ce9f15b19deeed9de4f99769fa96d94696d19e8f31518f28218d69c586f1b986e889852a2d7e17517cf08d7ce69979b69978ab3d77fd8e766b9a75d7b974aafd7149a36f73766dc5436dc2f76abf2267dd226774616486116481796294465f9cdf5f9a935f06cf5f04835e71835d40cb5cb0175cae8f
theorem h1092_0 : d1092.checked b1092_0=true := by decide +kernel

def b1092_1 : List Nat := wordBlock 24 47 0xe4a26ae2e40ee2df76e1b7eee1b356e14211e121dee11f92e11d46e11afadff5bedff126de2be6dbd9a9dbd5d5db414dd98169d97d95d895b6d8560dd85549d85239d85175d68e81d5fd09d5f935d51092d05c3ecc99e5c9b02dc9a885c91a1dc91275c74ebdc6f74dc6c1ddc6be09c6bbbdc6ba35c62bcdc62425c2c3c1c066e9bbd295b6845da7e92aa75876
theorem h1092_1 : d1092.checked b1092_1=true := by decide +kernel

def bad1092 : List Nat := (b1092_0 ++ b1092_1)
theorem ok1092 : d1092.checked bad1092=true :=
  (PointBits.Chart.checked_append _ h1092_0 h1092_1)

def codes1108 : Array Nat := (wordBlock 8 60 0xa10ba10ba10ba10ba10ba10ba10ba10b00000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1108 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0x9999999900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1108_0 : List Nat := wordBlock 22 60 0x762475d4bfa7526b9c8ade722869c870a721919c555f6e8219b589e69f389a49af69209da45db69081d9f7c3664d397ce375f298d6f1b75ba21d6627258b6dd578de55da495744655c7e94dd724f58893d18a4cf7193392e447b891173a4340190cdba40eb290060f3d44d8d12632df1c8a1322283a289de6724a6388feae1a25985f8b2170fdc50f1e141dd8482670fade83b6bf0ecbac34ab20c07981de4206a61c0f4ae ++
      wordBlock 22 40 0xd26d3749779d134d73dd62c8a41721fd5c847971d02ac51ca713df9c381a708329c015c7004adc00366ffc41bc9e1adf775b6e32adb5bab6c48adaed6a9b6e6a5b81a66d2a7cfcd9e384a767d5970a56521cd90cf663b94e8ed5761666a83c20a019697b5f65e0c31782175d8db5
theorem h1108_0 : d1108.checked b1108_0=true := by decide +kernel

def b1108_1 : List Nat := wordBlock 22 14 0xe4c3db9294ee2e0278398dddb4fb76596db5c476d279daab475ea9ad588d755841d27c8749d99
theorem h1108_1 : d1108.checked b1108_1=true := by decide +kernel

def bad1108 : List Nat := (b1108_0 ++ b1108_1)
theorem ok1108 : d1108.checked bad1108=true :=
  (PointBits.Chart.checked_append _ h1108_0 h1108_1)

def codes1116 : Array Nat := (wordBlock 8 60 0xa1650000a16500000000a10b0000a10b00000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1116 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.high 2) (.low 2)]
  ⟨[.tip,.mark,.run,.mark,.mark,.mark],[2,14,49,14,14,14],(wordBlock 2 60 0xb0b0090900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1116_0 : List Nat := wordBlock 22 30 0xcf7ebb086fdb7dac6ac2d2a9df2aa2cc2a65aca8f819a05c067cbf99e03c64c79d91f2564318d8e6df5b9d7669f07962c2f289c8c9dc1b25182c864f317d3785a9d6144f18432ae0f79983935e0bf53821c36
theorem h1116_0 : d1116.checked b1116_0=true := by decide +kernel

def bad1116 : List Nat := b1116_0
theorem ok1116 : d1116.checked bad1116=true :=
  h1116_0

def codes1136 : Array Nat := (wordBlock 8 32 0xa10ba10ba10ba10b0000000000000000).toArray
def d1136 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) .zero, .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x99990000).toArray.map (fun i => commands[i]!)⟩

def b1136_0 : List Nat := wordBlock 20 54 0xe4df1e4499e0f1edf452df07ede5c6d4359d25a5d1276c94c9c84b5c77b1c1f09b88f9b7e41b2325ac0fdabc82aa71daa1c1a9271a2a299df219d9c58af4a899da889c6724276b8de66dd66687a61d8b5ed265877b57cc34fc234aafb4a59f490f33dfee3ca7e3ba6a3a50a2ebc22debe2d65227e461fc0e1f2de1f1561c2a20216e01cef01396
theorem h1136_0 : d1136.checked b1136_0=true := by decide +kernel

def bad1136 : List Nat := b1136_0
theorem ok1136 : d1136.checked bad1136=true :=
  h1136_0

def codes1138 : Array Nat := (wordBlock 8 60 0xa187a169a1870000a187a169a187000000000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1138 : Chart :=
  let commands : Array Action := #[.empty, .directed (.high 3) (.low 3), .directed .zero (.low 4), .directed (.low 3) (.high 3)]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0x9b909b9000000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1138_0 : List Nat := wordBlock 22 18 0xe2905b7c2fedb3a9761311cbe5171821d79b2a5e190d77b309878f35c072d4718e4abd791fffa447b88a3e021694b83ec57
theorem h1138_0 : d1138.checked b1138_0=true := by decide +kernel

def bad1138 : List Nat := b1138_0
theorem ok1138 : d1138.checked bad1138=true :=
  h1138_0

def codes1140 : Array Nat := (wordBlock 8 32 0xa125a125a125a1250000000000000000).toArray
def d1140 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1), .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x99990000).toArray.map (fun i => commands[i]!)⟩

def b1140_0 : List Nat := wordBlock 20 42 0xe457adda4add4eed8f42d51e5d472dd21a9cbbd5c3169be661b1ab9b0549af535aba419c2cd99d498feea868da7c5a977d0a75609712726315a5ea3f52eab51e97509274f9134be1f459ba39eda32e4e302ba2b30a2922e28776261f21e2061dcaa196fe159e71469a
theorem h1140_0 : d1140.checked b1140_0=true := by decide +kernel

def bad1140 : List Nat := b1140_0
theorem ok1140 : d1140.checked bad1140=true :=
  h1140_0

def codes1144 : Array Nat := (wordBlock 8 60 0xa10ba169a169a169a10ba169a169a16900000000000000000000000000000000 ++
      wordBlock 8 4 0x0).toArray
def d1144 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 3) (.high 3), .directed .zero (.low 4), .directed (.low 4) .zero]
  ⟨[.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,49,14,14],(wordBlock 2 60 0xb999b99900000000 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b1144_0 : List Nat := wordBlock 22 60 0x8ba12a252fe8289d5cb12672a909c446e7050c9bf9666e2369b331a6b3519ac28e6a8d0da761769a13da42cb6834cd9873764b06d8bb8f62987d659f658d1c961fc65826495be8a55e37954dfe525f194926a3c507cef3333aecd8ea8123a7b48e827e3823acd884b35cb6cd27d334498cc91c32eb2b8b81ce2d7128ac63a2b0378aa0b6282da87caf61e6ae874fb21ca8b871f761b7c98622230e9d581b04205ba4c14d8e ++
      wordBlock 22 40 0xc82f1712615c3d7670db0dc230c70854dc05306faeedbe90d6f63e5bc32eaea18ab9f01ae675ab9449ade5f6b7826adc072b6564aad8e9aa3786a4b6da8a036961c1a55c26916b9a3e7268893da1517a8089d9ea096792b59c48566e585933ffa4aa7a922ef63f4428c373a30872
theorem h1144_0 : d1144.checked b1144_0=true := by decide +kernel

def b1144_1 : List Nat := wordBlock 22 14 0xdfebb77f0f9d9605b6498ad48e574f669d3a2874c31dd236174427dd0b43740789ceb1b72198d
theorem h1144_1 : d1144.checked b1144_1=true := by decide +kernel

def bad1144 : List Nat := (b1144_0 ++ b1144_1)
theorem ok1144 : d1144.checked bad1144=true :=
  (PointBits.Chart.checked_append _ h1144_0 h1144_1)

def codes1152 : Array Nat := (wordBlock 8 32 0xa125a125a125a1250000000000000000).toArray
def d1152 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.high 1), .directed .zero (.low 3)]
  ⟨[.tip,.run,.run,.mark,.mark],[2,49,49,14,14],(wordBlock 2 32 0x99990000).toArray.map (fun i => commands[i]!)⟩

def b1152_0 : List Nat := wordBlock 20 42 0xe3f5add40dd4b29d1ac5c315ec1429c12a1be71ab078aacca1a24eaa24269c2f59a0818fecd8bf698bc5986a457ccaa79349763a971d1a660c26430f5ff9658d82531924f8fa4d07f4544e4538a3c6d33a45f3347e302aa2c3472c03727b36197271749a173121407a
theorem h1152_0 : d1152.checked b1152_0=true := by decide +kernel

def bad1152 : List Nat := b1152_0
theorem ok1152 : d1152.checked bad1152=true :=
  h1152_0

end Seven.GateBits.Sparsegamma0betaPlan4
