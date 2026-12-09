module

public import Draft.Core.GatePointBits
public import Draft.Core.GateChunkBits

@[expose] public section

/-! # Single-request tests for the signed exterior colours -/

namespace Seven.GateBits.Sparsebeta1betaPlan118

open GateTable PointBits

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def codes2476 : Array Nat := (wordBlock 8 60 0xe3000d0000000000e3000d000000000000000000c100000000000000c1000000c100c10000000000c100c10000000000 ++
      wordBlock 8 60 0x0 ++
      wordBlock 8 8 0x0).toArray
def d2476 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 5) .zero, .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 2 60 0xc800c8000040004044004400 ++
      wordBlock 2 60 0x0 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2476_0 : List Nat := wordBlock 26 60 0x969c69e5a6e5196945f25a4e269671c4e59c537966f16a59ba7e965bbaa596dfc964c1065925898ee829a3b9d508ee2cd23b87de8ebd84a3af4368eba3e23ae80a8eaa28a3aa7b48e9cc0a3a5d92871959e1c638b870ea0e1c38a78708ac21c21c27f7fa91fdfb4e7f67c7dfd9d437f5a609fd67a67f51bd9fd46087f47049fd1b247f3f8edfcd35b77d621ddf553177a5881de953277a02b9de7fc070248fdc08ee97021e19c084307004a3dc010b368704f9a1bde8684858da11f87683d079a0f330 ++
      wordBlock 26 40 0xbcc555ee96464ba58a22e88b8eb9cfd56e73e67b7d34aadf4b4eb2ca216cb252fb2a4d8eca9187b2917ceca4505b22ef12c8b9e8b00bb02c02dd2b005ac2b385aeac27366b09983ac0f21eabbffaaaefc32a99d53aa6719691cbd8a47220a8e12b2a34f1c28d3a94a2ebb928bab8e9c996d67263d99b877fe6e1d119b377aa6cda94
theorem h2476_0 : d2476.checked b2476_0=true := by decide +kernel

def b2476_1 : List Nat := wordBlock 26 23 0x31d3946c74d7c31ca424c7289231c56b4c71571b193f00c64eeab16a281c5a1cdf16855bc2f47cb06a7e0c1a922b0612bec18438b05c54ec171182fdd0bbbf73f36fa6dffbe9aaa6fa5f49
theorem h2476_1 : d2476.checked b2476_1=true := by decide +kernel

def bad2476 : List Nat := (b2476_0 ++ b2476_1)
theorem ok2476 : d2476.checked bad2476=true :=
  (PointBits.Chart.checked_append _ h2476_0 h2476_1)

def codes2478 : Array Nat := (wordBlock 8 60 0xe300e30000000000e300e300e300000000000000e300000000000000000000e3000000c1000000e3000000c100000000c100c10000000000c100c100 ++
      wordBlock 8 60 0x8700008700000087000000870000008700000000690000c169000000690000c169000000000000c100000000000000c100000000000000 ++
      wordBlock 8 8 0x870000).toArray
def d2478 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 3) (.high 3), .directed (.high 3) (.low 3)]
  ⟨[.tip,.tip,.mark,.run,.mark,.mark,.mark],[2,14,14,49,14,14,14],(wordBlock 3 60 0x410000410400000400000002001002001000208000208 ++
      wordBlock 3 60 0x1008008008008000c02c00c02c0000200000200000 ++
      wordBlock 3 8 0x100).toArray.map (fun i => commands[i]!)⟩

def b2478_0 : List Nat := wordBlock 26 60 0xc8e07c3110ffdc441b2b0e525ac288eef09e36bc0fe84ef860cdbbee3a6ef8351bb5b6eeed660dba50712dc9be2b421b42c6ac20af05156bae345aeb0c76b6478dad90bc2aa957ea8c4e3a9e152ea45053a8652129f3288a64a9b599296d25fece197fb01a5db595976cd460e77e2827b24e09c1af741cf11ce2b727385801b85a096e13d41b14c31644962175964e5d62f717580de5cc894d58f313563745d58bcef4d552fd1f761047d56511f4adc31b2fc0ba71da296dda49b5fc51c7ab8c5d3b9b
theorem h2478_0 : d2478.checked b2478_0=true := by decide +kernel

def bad2478 : List Nat := b2478_0
theorem ok2478 : d2478.checked bad2478=true :=
  h2478_0

def codes2486 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000e3000000c1e30000c1e30000c1e30000c1e30000 ++
      wordBlock 8 4 0x0).toArray
def d2486 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 1) (.low 5), .directed .zero (.low 4)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0x4040404090909090 ++
      wordBlock 2 4 0x0).toArray.map (fun i => commands[i]!)⟩

def b2486_0 : List Nat := wordBlock 24 15 0xc73209c23672be2099bb57afb8d420b32c04ac93f6abfd3da164ce9d542a9c888f9a10415e74da585ca04c063f
theorem h2486_0 : d2486.checked b2486_0=true := by decide +kernel

def bad2486 : List Nat := b2486_0
theorem ok2486 : d2486.checked bad2486=true :=
  h2486_0

def codes2488 : Array Nat := (wordBlock 8 60 0xe3000000e3000000e3000000e3000000e3000000e3000000e3000000c1000000c1e30000c1e30000c1000000c1000000c1e30000c1e30000c1000000 ++
      wordBlock 8 60 0xa900a9000d0000000000000000000000c1000000c10d00000000000000000000c1000000c10d00000000000000000000e3000000 ++
      wordBlock 8 8 0xa900a9000d000000).toArray
def d2488 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 5) .zero, .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x400400400400400400400200280280200200280280200 ++
      wordBlock 3 60 0x8206000000002002c00000002002c0000000400 ++
      wordBlock 3 8 0x820600).toArray.map (fun i => commands[i]!)⟩

def b2488_0 : List Nat := wordBlock 26 60 0x9de8836754f199ceb532734cc39cb49b671afd49bdcb3e6f32539bad34e6d85a49b5965e6cb61a9a42aae675dfc99558f2653aff994c2de64e5ad9927a06648a97991fe6663237f984ede2613654984433e60efe79831716605ff6981691a5f392297c4e765ec89397ae18e5ea56097975ae5e47d1937bf623128488729d1df7b95777c5e21c05fc0604df317d89eb5f6186966e25b59b805560c24b54217894a0c3d4b561f92b11ff4ac44d91b273142a9ce1008a9e3c63f30d72d5435385c4d12505 ++
      wordBlock 26 40 0xad6a132b59d94ac23f46aa425ea94c6b2a4d695a93593ea48a0da910206a41b09a906bf2a40fb7a7aba9e9aae61a688fb699fe69a65a1669942d5a5fc4c697cac3a5f019e91985ea3c40da8e1456a20dee2883764a2045d287ecaea1d5a9287569aa1d4de281c506a04c3fa812bd09f7d5327b9d5e9edd2267b2cd29eaf11a7a4bba
theorem h2488_0 : d2488.checked b2488_0=true := by decide +kernel

def b2488_1 : List Nat := wordBlock 26 60 0xc437fa7101c83c401c4f0b5e65c2ce3830aedd6c2ab2eb0aa8e6c2a853b0771b9c1bf5d7069dcfc053dceff8985beab9e6faae25bc2464af06c0dbc0840ef00f53bc0341eeff87bbb97b56edf3a5bb5e4ceed73d7ba73712e80bc0b83607ade5cb2b77bcb6ddef03b7726a2dd8d28b75faaadd7e9eb60832ad7ed08b5e8802d73174b59d782d38790b4d2c42d33aadb467ececdd1dbb31cc12cbf7c0b2f7daacb12f0b06d7bac1b5a8aee3802baf7ecaeb499ebab4bfaeac09ebaac2aaddce42b69d30 ++
      wordBlock 26 8 0xc86a54b20d91dc7755771d9ef3c74c87f17addfc5eb6d711860d
theorem h2488_1 : d2488.checked b2488_1=true := by decide +kernel

def bad2488 : List Nat := (b2488_0 ++ b2488_1)
theorem ok2488 : d2488.checked bad2488=true :=
  (PointBits.Chart.checked_append _ h2488_0 h2488_1)

def codes2490 : Array Nat := (wordBlock 8 60 0x6500000065000000650000000000c1000000c1000000c1000000c100e3000000e3000000e3000000e3000000c100c100c100c100c100c100c100c100 ++
      wordBlock 8 4 0x65000000).toArray
def d2490 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 1) (.low 5), .directed (.high 2) (.low 2)]
  ⟨[.tip,.tip,.run,.run,.mark,.mark],[2,14,49,49,14,14],(wordBlock 2 60 0xc0c0c0040404048080808044444444 ++
      wordBlock 2 4 0xc0).toArray.map (fun i => commands[i]!)⟩

def b2490_0 : List Nat := wordBlock 24 33 0xc84e15c73209c0332dbe2099ba7d7ab7374bb630d8b42374b32c04b022e8aaab57a92806a69129a58a46a452cca39120a245e69e2b1e9d44249c8e079b3b879a1acf9916849877718540be787b9572aedc69456a68d1f56742ea66e97065e83065ce35
theorem h2490_0 : d2490.checked b2490_0=true := by decide +kernel

def bad2490 : List Nat := b2490_0
theorem ok2490 : d2490.checked bad2490=true :=
  h2490_0

def codes2494 : Array Nat := (wordBlock 8 60 0xc10000000000c1000000000000000000c10000c10000a9c100c100c1000000c1000000c10000a9c100c100c1000000c1000000 ++
      wordBlock 8 60 0xc100000000000000c100000000000000c100000000000000c1000000000000c1 ++
      wordBlock 8 8 0x0).toArray
def d2494 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.high 4) (.low 4)]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 2 60 0x10010000104244404042444040 ++
      wordBlock 2 60 0x4000400040004001 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2494_0 : List Nat := wordBlock 26 51 0x3210ba4c3fd8f70b38dec2b214b0a57c6c279ceb001973bc11a2af02106bbe2bdaef6572bb4b29ee49a4cb5f5a2ed765ffb5bd5ced684e7b41ce4acc8c44aed0bcebaf7ebaea1d7eb9cbcbad85726aed9c5a7447de9a8beca674162995fcca6453129467329f28e9a7be6a09ec16227a49f49e891c26562cf9833b025f08038236d25d5c4ba6d1d5313c3cd040ca67ce62f7e320bdf8c6e2e32a63df8a5f00e1c99bb06c4f7e
theorem h2494_0 : d2494.checked b2494_0=true := by decide +kernel

def bad2494 : List Nat := b2494_0
theorem ok2494 : d2494.checked bad2494=true :=
  h2494_0

def codes2496 : Array Nat := (wordBlock 8 60 0xe3000000000000000000000000000000e300000000000000c1000000c100c100c10000000000c100c1000000c100c100c10000000000c100 ++
      wordBlock 8 60 0xd00000000000000000000008b0000000d00000000000000c1000000c18b0000c100000000000000c1000000c18b0000c10000000000000000000000 ++
      wordBlock 8 8 0x8b000000).toArray
def d2496 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 5), .directed (.low 1) (.low 6), .directed (.low 4) (.high 4), .directed (.low 5) .zero]
  ⟨[.tip,.tip,.mark,.mark,.run,.mark,.mark],[2,14,14,14,49,14,14],(wordBlock 3 60 0x400000000000400000200208200008200208200008 ++
      wordBlock 3 60 0x8000000006008000002002c02000002002c0200000000 ++
      wordBlock 3 8 0x600).toArray.map (fun i => commands[i]!)⟩

def b2496_0 : List Nat := wordBlock 26 60 0xa43f1c290d6c2a4304a28f65faa3c6a7a8ce50fa32fd868ad962a2aced2873116a1b96ea840b949db1a6276aba29d9ecf27650949d8ab9a76154c9d2e57e749e699d1b80e74435b9d076b67408139cd0172733d4c9c8eafe7215119c71892709eed9c20fde7053919c0a3a670033b9bfb6866f81d79be013e6e79109b78aea6dbe1f9b633de6d8c339b221666c3cfd9ae91fe6b7e3a9ad91766b0abd82aa0a20a981473df44dcf62476e4567db8f57766ca0799726fe6528bbd766e36566da1d204228 ++
      wordBlock 26 40 0xb730b82dc6c84b33647acc42c8b29cca6ca6aafb29aaaaca4d7bb236076c88cc1b1290eac40de4b0a5c06c200abb022442bff2baaed0be6bb42f3ac0e606afee25ab84846ad7bbbab08882abd6c4aa8445ea9f621aa716eea99b13aa5d596a95fcba9774b6a546d7a8f3fd2a3399ea714f3e93806ca4cd442917274a455dfa912718
theorem h2496_0 : d2496.checked b2496_0=true := by decide +kernel

def b2496_1 : List Nat := wordBlock 26 47 0x3209e53c81e2971e911ac79adb31cf926c73b63b1ced8bc72b72b1a76a8c6943eb18c173c60ac77165ab8c58d42b0ac857c2b214b064b41c18d1cf06346dc16d3af024d4ac0807bb004011bffd2d6fdbc15bf6599efc259fbef690efa1563be7281ef0468dbc11a2ae9aadeba63fa2e95f82ba4d36ae90f2cba3e64ae78434b9bb77ae31039b8baa2ee10300b83754adf501db7ae71edce88e
theorem h2496_1 : d2496.checked b2496_1=true := by decide +kernel

def bad2496 : List Nat := (b2496_0 ++ b2496_1)
theorem ok2496 : d2496.checked bad2496=true :=
  (PointBits.Chart.checked_append _ h2496_0 h2496_1)

def codes2515 : Array Nat := (wordBlock 8 60 0x8109810900000000000000000000000000000000 ++
      wordBlock 8 60 0x810981c30000000000000000000000000000000000000000 ++
      wordBlock 8 8 0x0).toArray
def d2515 : Chart :=
  let commands : Array Action := #[.empty, .directed (.low 4) .zero, .directed .zero (.low 4), .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.mark,.mark,.mark,.mark,.mark],[2,14,14,14,14,14,14],(wordBlock 2 60 0x9900000000 ++
      wordBlock 2 60 0x9b0000000000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2515_0 : List Nat := wordBlock 24 48 0xe15723e1571de0cbcbe0cbc5d8752dd87528d75e7dd75e78c8a3adc8a3aac701a5c701a276a7c976a7bd7692f07692ea761c71761c6575fab275faa874f0e874f0e274e40274e3f85ca6625ca65f5a79025a78ff4b0f274b0f2249f87749f87242435542434f41b7fd41b7f72206c52206c220f01520f01211061411060f107abc107ab70a95a50a959f08684508683f
theorem h2515_0 : d2515.checked b2515_0=true := by decide +kernel

def bad2515 : List Nat := b2515_0
theorem ok2515 : d2515.checked bad2515=true :=
  h2515_0

def codes2516 : Array Nat := (wordBlock 8 60 0xa10ba10ba10ba10ba10ba10ba10ba10b0000000000000000a100a100a100a100 ++
      wordBlock 8 60 0xa10b0000a10b0000a10ba1e3a10ba1e30000000000000000a1000000a100000000000000 ++
      wordBlock 8 8 0x0).toArray
def d2516 : Chart :=
  let commands : Array Action := #[.empty, .directed .zero (.low 4), .directed (.low 4) .zero, .directed (.low 1) (.low 6)]
  ⟨[.tip,.tip,.run,.mark,.mark,.mark,.mark],[2,14,49,14,14,14,14],(wordBlock 2 60 0x6666666600004444 ++
      wordBlock 2 60 0x606067670000404000 ++
      wordBlock 2 8 0x0).toArray.map (fun i => commands[i]!)⟩

def b2516_0 : List Nat := wordBlock 25 60 0x77b8763bd1831d3fef8e20af170e553b872a99c39544e1caa16efe4ab771c1dbb8e04ddc6ff6ee37eb703e21b5d988d5daea6ab7e0355bef5aadf74d56fb7695befb48033d9f8076cde659633f012f34451716d5ab8b6aa58c1822a1621d50b102a6e2b74cad9624f5131192a327f448d3fa2459fd1228fe8910771b3d3571611ab8af4d2ac44638cb72f49b5138a6c89c53624e29ad2714d6127b3609105503574471aba218d5d1046ae87a32c63f1290a6041eae010d0780436fd ++
      wordBlock 25 40 0x928ec348fc5a246e33b225c568fa5cb472a4de2cdae5164d4a8b067d457886a2b6e7515ac828ac0d1455dbaa24b8d3122822890eb5447ca2a23cfa50ee1df8770eec3b876a1dc3ab0ae9ca7f270a3f8b7b1fc1b88fded9c7e0a933ea004df50024fa800e7d4006bcca835e412f8f1f40c78cf263c62371df6278ef865c
theorem h2516_0 : d2516.checked b2516_0=true := by decide +kernel

def b2516_1 : List Nat := wordBlock 25 60 0xb3dea5d9ef522cf24dd662f55b2913dd8d099ec22a0f611501b08a7e58453eec0d0535c4db9ac700dd5e249aada14956bb34ab4d8655995d2a95dcf54aee4aa5770d52bb7aa672354c6e64a130f25095cb283c28941d68ca09ae2504815281952940b5249d1d02ce6b1ba71d6ff38eb799c4adf4e082ce6f806b372a259b74eacdaabb66d001b363fbd9b0fcacd7c9ca6a64bb34b0e29a080d4d0190e6081712fb56097daadcbed5625f6aad2a9136932ff6c96a37a4b3c4d25283e ++
      wordBlock 25 40 0xc1690a60b1d73052389825174c103a4e07cce7034db3819169c09dd4e0498e6ff20797ecdf6bee7065eace1af339ad799cd3bcce685e67336ee71fd758260ba9b3c5d45942e9859b742205b9ba245cba756e5a8cb72b43db93f52dc81f62e33dcb7171cbb655ec5b262bad8f10d6c3836b606ab5addd1ed24ef1681dc6
theorem h2516_1 : d2516.checked b2516_1=true := by decide +kernel

def b2516_2 : List Nat := wordBlock 26 60 0x9958b9e6280ed98a03ae6280ea98a03a24c207f918f95e3cc1e88b4a4da21902185e3bca10702983cdf020f37bd83cdeea0f37b783226f20c55bb83156e1fd7c3b7eace29dfe91f77ea5b5dfa9687680991d7320874d6871d2e3a074b8e6dd2e39874b8e59c6c84970bc18dc2f05d70bc161c2f05770505a5b92ee36e43235b90c876db82f5ad249669d441da4885a67f28799d8be66679fdd8d8af962dcc118b72ff62d76658a8654628a06587a2be6172fe58501ac6112dd183d58c60e7fd18348d9 ++
      wordBlock 26 40 0xa30fe168c3f7fa2fa71289bacfa24c432884ff0a1ebca28719b4a1be63286d964a1ae4f286637ca196312862de4a188cb285a05fa164a968591d3a14b02283dfc6a0e778a838872a0d51c283546ea0d519a835464a0ccaca831d42a0b519282c9aca0a7b328294149fec1f26f46be9bd1af66f46b99bd1ae26562f19958bb66562eb
theorem h2516_2 : d2516.checked b2516_2=true := by decide +kernel

def b2516_3 : List Nat := wordBlock 26 60 0xb11c03ac44fe6b0f9556c2addeaf31a1abc3076aef399ebb8e23aee3876bb8e18aee385eb87688ad194e6b142e1ac4b5c6b10d49ac35ec6b0b5efabf0686afa62dabe9226af745fabb4e5eae5491ab92766ae1ef9ab85106ac3b13aacc522aae40faaab9deaa8e4faa9e37ea820a3a9d5ca2a72c48a9c5b62a709f3a9c27c2a709eaa9c279aa6ebf8a982906a5f4d1a97a866a5d4a9a8bbddaa00d79a709c469c270ca6f1a5e9b3d71a68923e944986a4e71ca919b84a4643329165eca456cd28fa3b4 ++
      wordBlock 26 40 0xb9689c6e56f08b933902e45629b908246e40069b8fabe6e376acb8d1cd2e344beb81f026de2569b7513a6dd24c1b741266dce471b71ba2ad8ca01b61a61ad86983b60faa6d7275cb589886d61b69b57c226d5e5d1b576eced5dbb2b576e9ed5dba6b50e6aad3d6f9b4eb066d396a9b4daf26cc5f38b23a592c88069b156f7ac4c5d8
theorem h2516_3 : d2516.checked b2516_3=true := by decide +kernel

def b2516_4 : List Nat := wordBlock 26 41 0x31cb6dbc6f4ac31b9d22c6e74771b9d1ac6e746319ee2ac63082b15cb33c52a4d3119928c3e360f0eaad2c35fae30d1e3ac3220ab0c47dac25ef9b0702dfc12f9fefeeecbbe1db7ef6b9ebbd9b2b6f5ade7bd3debef481c7bd130bef294b7bc8f982f21e3ebc878eef21e38bc878d6f03c77bb99116ea5fd6b9ac262e602e9b978b06e5c299
theorem h2516_4 : d2516.checked b2516_4=true := by decide +kernel

def bad2516 : List Nat := ((b2516_0 ++ b2516_1) ++ (b2516_2 ++ (b2516_3 ++ b2516_4)))
theorem ok2516 : d2516.checked bad2516=true :=
  (PointBits.Chart.checked_append _ (PointBits.Chart.checked_append _ h2516_0 h2516_1) (PointBits.Chart.checked_append _ h2516_2 (PointBits.Chart.checked_append _ h2516_3 h2516_4)))

end Seven.GateBits.Sparsebeta1betaPlan118
